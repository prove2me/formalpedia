-- Prove2me | solution 1 for GlobalTheory.Pst.unr_wdPst
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-04T05:40:04.202684+00:00
-- url     : https://prove2.me/submissions/a190b2e1-9014-498c-8a8d-98340bb4a6b3

import Mathlib
import Definitions.hex_df.hex_26.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_FiniteDimensionalLetter
import Definitions.hex_f7.hex_8b.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_FiniteDimensionalWdSpace
import Theorems.hex_f3.hex_60.Thm_GlobalTheory_Pst_wdRep_ineIncl
import Theorems.hex_fd.hex_6f.Thm_GlobalTheory_Pst_wdPst_of_isPst
import Theorems.hex_37.hex_d7.Thm_GlobalTheory_Pst_weilD_ineIncl
import Theorems.hex_4e.hex_e9.Thm_GlobalTheory_WeilDeligne_WD_unr_mk
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GlobalTheory.WeilDeligne.WD.unr_mk



set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.WeaklyAdmissibleFiltrations Polynomial TensorProduct Module
open NumberField IsDedekindDomain Formalism.ConjugateSelfDual ReciprocityTheory.Gal GlobalTheory.WeilDeligne
open GlobalTheory GlobalTheory.Pst
variable {l : ℕ} [Fact l.Prime] (P : LocPrime l) (ι : Om l ≃+* ℂ)
variable {E Ω : Type} [Field E] [NumberField E] [Field Ω] [Algebra E Ω]
  {O : Type} [CommRing O] [Algebra ℤ_[l] O] [TopologicalSpace O]
variable [IsAlgClosure E Ω] {A : ValuationSubring Ω} {w : HeightOneSpectrum (𝓞 E)}
  (Bw : LocBridge l E Ω (Dec (F := E) A) O) (h : IsPlaceOver A w) (hj : Induces Bw)
  {LL : FinExt l} {V : Type} [AddCommGroup V] [Module ↥LL.1 V] [Module ℚ_[l] V]
  [IsScalarTower ℚ_[l] ↥LL.1 V] (ρ : Representation ↥LL.1 ↥(GK Bw.Kw) V)
variable [FiniteDimensional ↥LL.1 V]
variable {P ρ}
namespace GlobalTheory.Pst
theorem _root_.solution (hV : IsPst P ρ) : (wdPst P ι Bw h hj ρ).unr ↔ wdN P ι ρ = 0 ∧
    ∀ (σ : ↥(Ine (F := E) A)) (x : ↥(Dpst P ρ)),
      wdMk P ι ρ (actD P ρ (weilToGK Bw h (ineIncl h σ)) x) = wdMk P ι ρ x := by
  have := hV.finite
  rw [wdPst_of_isPst ι Bw h hj hV, WD.unr_mk, WDRep.Unr, wdRep_N]
  refine and_congr_right fun _ => forall_congr' fun σ => ?_
  rw [wdRep_ineIncl, ← weilD_ineIncl]
  exact ⟨fun h1 x => by rw [← wdRho_mk P ι Bw h hj, h1]; rfl, fun h1 => wd_ext P ι ρ h1⟩
end GlobalTheory.Pst
