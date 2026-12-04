-- Prove2me | solution 1 for GlobalTheory.Pst.Test.frobEig_wdPst_of_phiD
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-04T07:23:14.441646+00:00
-- url     : https://prove2.me/submissions/e0480cdd-aa23-45e5-a6a7-0c04b7bbdc45

import Mathlib
import Definitions.hex_f7.hex_8b.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_FiniteDimensionalWdSpace
import Definitions.hex_49.hex_1c.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_EqZeroOfWdMkPhiDPow
import Definitions.hex_9a.hex_ac.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_FinrankLetterHomComp
import Definitions.hex_4a.hex_32.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsKurOfActStFixed
import Definitions.hex_9d.hex_5c.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_FiniteDimensionalAdjoinRange
import Definitions.hex_0e.hex_3e.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsLocalPrimeAinf
import Definitions.hex_c1.hex_89.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_WdPstCycRepNeTrivWD
import Theorems.hex_7b.hex_12.Thm_GlobalTheory_Pst_Test_weilD_of_phiD
import Theorems.hex_66.hex_c9.Thm_GlobalTheory_Pst_Test_apply_eq_of_nilpotent
import Theorems.hex_e6.hex_ba.Thm_Formalism_FrobeniusOrbits_Final_frob
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_58.hex_a0.Thm_Formalism_MainNotions_G_HEv_ne_zero
import Theorems.hex_15.hex_4b.Thm_GlobalTheory_Pst_LetterDim_finrank_wdSpace
import Theorems.hex_64.hex_89.Thm_GlobalTheory_Pst_lpDim_wdPst
import Theorems.hex_fd.hex_6f.Thm_GlobalTheory_Pst_wdPst_of_isPst
import Theorems.hex_ac.hex_1c.Thm_GlobalTheory_WeilDeligne_WD_card_eig


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option synthInstance.maxHeartbeats 400000
set_option maxHeartbeats 800000
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.WeaklyAdmissibleFiltrations Polynomial TensorProduct Module
open NumberField IsDedekindDomain Formalism.ConjugateSelfDual ReciprocityTheory.Gal GlobalTheory.WeilDeligne
open GlobalTheory GlobalTheory.Pst GlobalTheory.Pst.Test
variable {l : ℕ} [Fact l.Prime] (P : LocPrime l) (ι : Om l ≃+* ℂ)
variable {E Ω : Type} [Field E] [NumberField E] [Field Ω] [Algebra E Ω]
  {O : Type} [CommRing O] [Algebra ℤ_[l] O] [TopologicalSpace O]
  [IsAlgClosure E Ω] {A : ValuationSubring Ω} {w : HeightOneSpectrum (𝓞 E)}
  (Bw : LocBridge l E Ω (Dec (F := E) A) O) (h : IsPlaceOver A w) (hj : Induces Bw) (LL : FinExt l)
variable {LL} {V : Type} [AddCommGroup V] [Module ↥LL.1 V] [Module ℚ_[l] V]
  [IsScalarTower ℚ_[l] ↥LL.1 V] (ρ : Representation ↥LL.1 ↥(GK Bw.Kw) V) (x : ↥(Dpst P ρ))
namespace GlobalTheory.Pst.Test
theorem _root_.solution [FiniteDimensional ↥LL.1 V] (h1 : finrank ↥LL.1 V = 1) (hV : IsPst P ρ)
    (hx : ∀ g, actD P ρ g x = x) (hφ : ∀ n : ℕ, (phiD P ρ ^ n) x = ((l : ↥LL.1)⁻¹ ^ n) • x)
    (hv : wdMk P ι ρ x ≠ 0) : (wdPst P ι Bw h hj ρ).frobEig = {((normV w : ℕ) : ℂ)} := by
  have := hV.finite
  have hd : finrank ℂ (WDSpace P ι ρ) = 1 := by
    rw [LetterDim.finrank_wdSpace l P ι _ LL _ _ hV, h1]
  have hcard := WD.card_eig (wdPst P ι Bw h hj ρ) (frob h)
  rw [lpDim_wdPst ι Bw h hj hV, hd] at hcard
  obtain ⟨a, ha⟩ := Multiset.card_eq_one.mp hcard
  obtain ⟨u, -, hk, -, -, hu⟩ := wdRep_spec P ι Bw h hj ρ
  have huv := apply_eq_of_nilpotent hd hv _ hk
  have he : (wdRep P ι Bw h hj ρ).ρ (frob h) (wdMk P ι ρ x) = ((normV w : ℕ) : ℂ) • wdMk P ι ρ x := by
    have h1 := LinearMap.congr_fun (hu (frob h)) (wdMk P ι ρ x)
    rw [deg_frob, zpow_one, End.mul_apply, huv] at h1
    rw [← h1, wdRho_mk, weilD_of_phiD P Bw h ρ x hj hx hφ _ deg_frob, wdMk_smul]
    have e : ι ((((normV w : ℕ) : ↥LL.1)) : Om l) = ((normV w : ℕ) : ℂ) :=
      map_natCast (ι.toRingHom.comp (algebraMap ↥LL.1 (Om l))) _
    rw [e]
  have hm : ((normV w : ℕ) : ℂ) ∈ (wdPst P ι Bw h hj ρ).eig (frob h) := by
    rw [wdPst_of_isPst ι Bw h hj hV, WD.eig_mk, mem_roots (LinearMap.charpoly_monic _).ne_zero,
      ← End.hasEigenvalue_iff_isRoot_charpoly]
    exact End.hasEigenvalue_of_hasEigenvector ⟨End.mem_eigenspace_iff.mpr he, hv⟩
  rw [ha, Multiset.mem_singleton] at hm
  rw [WD.frobEig, ha, hm]
end GlobalTheory.Pst.Test
