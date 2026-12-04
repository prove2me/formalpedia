-- Prove2me | solution 1 for GlobalTheory.Pst.EnlargeCoeff.dQ_weilD
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-04T07:35:00.579567+00:00
-- url     : https://prove2.me/submissions/68c4b1b2-3533-4d36-89d4-dac728b15c80

import Mathlib
import Definitions.hex_f7.hex_8b.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_FiniteDimensionalWdSpace
import Definitions.hex_b3.hex_04.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_CommuteIsNilpotentOfUnipotent
import Definitions.hex_9a.hex_ac.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_FinrankLetterHomComp
import Definitions.hex_20.hex_21.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_CharpolyWeilDelignePotSemistableEnlargeCoefficie
import Theorems.hex_8b.hex_eb.Thm_GlobalTheory_Pst_EnlargeCoeff_dQ_actD
import Theorems.hex_99.hex_f8.Thm_GlobalTheory_Pst_EnlargeCoeff_dQ_phiU_zpow
import Theorems.hex_fb.hex_fb.Thm_GlobalTheory_Pst_weilD_apply


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.MainNotions.N Formalism.ConjugateSelfDual ReciprocityTheory.Gal NumberField IsDedekindDomain Polynomial GlobalTheory.Pst
open GlobalTheory.WeilDeligne TensorProduct Module Formalism.WeaklyAdmissibleFiltrations
open GlobalTheory GlobalTheory.Pst GlobalTheory.Pst.EnlargeCoeff
variable {l : ℕ} [Fact l.Prime] (P : LocPrime l)
  {E Ω : Type} [Field E] [NumberField E] [Field Ω] [Algebra E Ω] [IsAlgClosure E Ω]
  {A : ValuationSubring Ω} {w : HeightOneSpectrum (𝓞 E)}
  {O : Type} [CommRing O] [Algebra ℤ_[l] O] [TopologicalSpace O]
  (Bw : LocBridge l E Ω (Dec (F := E) A) O) (h : IsPlaceOver A w)
  {LL LL' : Type} [Field LL] [Algebra ℚ_[l] LL] [Field LL'] [Algebra ℚ_[l] LL']
  {V V' : Type} [AddCommGroup V] [Module LL V] [Module ℚ_[l] V] [IsScalarTower ℚ_[l] LL V]
  [AddCommGroup V'] [Module LL' V'] [Module ℚ_[l] V'] [IsScalarTower ℚ_[l] LL' V']
  {ρ : Representation LL ↥(GK Bw.Kw) V} {ρ' : Representation LL' ↥(GK Bw.Kw) V'} {f : V →ₗ[ℚ_[l]] V'}
  (hf : ∀ g v, f (ρ g v) = ρ' g (f v))
  [FiniteDimensional ↥(MaximalUnramifiedExtension l) (DpstUr P ρ)] [FiniteDimensional ↥(MaximalUnramifiedExtension l) (DpstUr P ρ')]
namespace GlobalTheory.Pst.EnlargeCoeff
theorem _root_.solution (σ : ↥(Weil h)) (x : ↥(Dpst P ρ)) :
    dQ P hf (weilD Bw h P ρ σ x) = weilD Bw h P ρ' σ (dQ P hf x) := by
  rw [weilD_apply, weilD_apply, End.mul_apply, End.mul_apply]
  exact (dQ_actD P hf _ _).trans (congrArg _ (dQ_phiU_zpow P hf _ x))
end GlobalTheory.Pst.EnlargeCoeff
