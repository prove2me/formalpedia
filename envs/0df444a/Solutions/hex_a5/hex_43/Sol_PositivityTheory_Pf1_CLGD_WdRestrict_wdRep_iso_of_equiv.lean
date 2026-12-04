-- Prove2me | solution 1 for PositivityTheory.Pf1.CLGD.WdRestrict.wdRep_iso_of_equiv
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-04T08:27:40.431929+00:00
-- url     : https://prove2.me/submissions/52cb687f-5eef-42a7-adb3-ec5fac542edc

import Mathlib
import Definitions.hex_f7.hex_8b.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_FiniteDimensionalWdSpace
import Definitions.hex_18.hex_56.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_WdParameterMonodromyZeroIffPotentiallyCrystallin
import Definitions.hex_e0.hex_94.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_FiniteDimensionalFilDR
import Definitions.hex_d0.hex_f6.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_IsPotentiallySemistableCoefficientFieldEnlarge
import Definitions.hex_20.hex_21.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_CharpolyWeilDelignePotSemistableEnlargeCoefficie
import Definitions.hex_16.hex_92.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_LocalGlobalCompatibility_WdRestrict
import Theorems.hex_a2.hex_e5.Thm_PositivityTheory_Pf1_CLGD_WdRestrict_IsFSS_iso
import Theorems.hex_a1.hex_aa.Thm_PositivityTheory_Pf1_CLGD_WdRestrict_IsFSS_transport
import Theorems.hex_70.hex_48.Thm_GlobalTheory_WeilDeligne_IsFrobSS_iso


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.WeaklyAdmissibleFiltrations Polynomial TensorProduct Module
open NumberField IsDedekindDomain Formalism.ConjugateSelfDual ReciprocityTheory.Gal GlobalTheory.WeilDeligne GlobalTheory.Pst
open scoped Pointwise Topology
open PositivityTheory PositivityTheory.Pf1 PositivityTheory.Pf1.CLGD PositivityTheory.Pf1.CLGD.WdRestrict
open GlobalTheory.Pst.EnlargeCoeff
variable {l : ℕ} [Fact l.Prime] (P : LocPrime l) (ι : Om l ≃+* ℂ)
  {E Ω : Type} [Field E] [NumberField E] [Field Ω] [Algebra E Ω] [IsAlgClosure E Ω]
  {A : ValuationSubring Ω} {w : HeightOneSpectrum (𝓞 E)}
  {O : Type} [CommRing O] [Algebra ℤ_[l] O] [TopologicalSpace O]
  (Bw : LocBridge l E Ω (Dec (F := E) A) O) (h : IsPlaceOver A w) (hj : Induces Bw)
namespace PositivityTheory.Pf1.CLGD.WdRestrict
theorem _root_.solution {L₁ L₂ : FinExt l}
    {V₁ V₂ : Type} [AddCommGroup V₁] [Module ↥L₁.1 V₁] [Module ℚ_[l] V₁] [IsScalarTower ℚ_[l] ↥L₁.1 V₁]
    [AddCommGroup V₂] [Module ↥L₂.1 V₂] [Module ℚ_[l] V₂] [IsScalarTower ℚ_[l] ↥L₂.1 V₂]
    {ρ₁ : Representation ↥L₁.1 ↥(GK Bw.Kw) V₁} {ρ₂ : Representation ↥L₂.1 ↥(GK Bw.Kw) V₂}
    [FiniteDimensional ↥(MaximalUnramifiedExtension l) (DpstUr P ρ₁)] [FiniteDimensional ↥(MaximalUnramifiedExtension l) (DpstUr P ρ₂)]
    (e : WDSpace P ι ρ₁ ≃ₗ[ℂ] WDSpace P ι ρ₂)
    (hΦρ : ∀ σ y, e (wdRho P ι Bw h hj ρ₁ σ y) = wdRho P ι Bw h hj ρ₂ σ (e y))
    (hΦN : ∀ y, e (wdN P ι ρ₁ y) = wdN P ι ρ₂ (e y)) :
    (wdRep P ι Bw h hj ρ₁).Iso (wdRep P ι Bw h hj ρ₂) := by
  have hρ : ∀ σ, wdRho P ι Bw h hj ρ₂ σ = e.conjAlgEquiv ℂ (wdRho P ι Bw h hj ρ₁ σ) := fun σ => by
    ext1 y
    rw [LinearEquiv.conjAlgEquiv_apply]
    show _ = e (wdRho P ι Bw h hj ρ₁ σ (e.symm y))
    conv_lhs => rw [← e.apply_symm_apply y]
    exact (hΦρ σ _).symm
  have hN : wdN P ι ρ₂ = e.conjAlgEquiv ℂ (wdN P ι ρ₁) := by
    ext1 y
    rw [LinearEquiv.conjAlgEquiv_apply]
    show _ = e (wdN P ι ρ₁ (e.symm y))
    conv_lhs => rw [← e.apply_symm_apply y]
    exact (hΦN _).symm
  have h1 : IsFSS (wdRho P ι Bw h hj ρ₂) (wdN P ι ρ₂) (wdRep P ι Bw h hj ρ₂) := wdRep_spec P ι Bw h hj ρ₂
  have h2 : IsFSS (wdRho P ι Bw h hj ρ₁) (wdN P ι ρ₁) (wdRep P ι Bw h hj ρ₁) := wdRep_spec P ι Bw h hj ρ₁
  exact ((h1.iso (h2.transport e hρ hN)).trans (WDRep.iso_transport _ _).symm).symm
end PositivityTheory.Pf1.CLGD.WdRestrict
