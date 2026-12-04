-- Prove2me | solution 1 for GlobalTheory.Pst.QuotLine.roots_le_of_models
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-04T08:50:14.620354+00:00
-- url     : https://prove2.me/submissions/c5d75052-1dee-405e-99b9-3cb0c3b12e84

import Mathlib
import Definitions.hex_f7.hex_8b.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_FiniteDimensionalWdSpace
import Definitions.hex_92.hex_46.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_AutomorphicForms__DeRhamPotSemistable_a8a97212175ac1d0
import Definitions.hex_e0.hex_94.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_FiniteDimensionalFilDR
import Definitions.hex_49.hex_1c.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_EqZeroOfWdMkPhiDPow
import Definitions.hex_9a.hex_ac.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_FinrankLetterHomComp
import Definitions.hex_b3.hex_04.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_CommuteIsNilpotentOfUnipotent
import Definitions.hex_b5.hex_57.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_KummerNotFrac
import Definitions.hex_6f.hex_09.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_IsPotentiallySemistableCoefficientFieldEnlargeStatement
import Definitions.hex_b7.hex_a6.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_CharpolyWeilDelignePotSemistableEnlargeCoefficieStatement
import Definitions.hex_77.hex_3d.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_FinrankDpstUnramifiedLeDimRepresentationStatement
import Definitions.hex_d5.hex_28.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_DpstRankLeDimensionStatement
import Definitions.hex_57.hex_bd.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_LocalGaloisRepInducedMatches
import Theorems.hex_04.hex_2d.Thm_GlobalTheory_Pst_QuotLine_enl_isPst
import Theorems.hex_1f.hex_24.Thm_GlobalTheory_Pst_QuotLine_enl_charPol
import Theorems.hex_ca.hex_06.Thm_GlobalTheory_Pst_QuotLine_charpoly_dvd_one_field
import Theorems.hex_58.hex_a0.Thm_Formalism_MainNotions_G_HEv_ne_zero
import Theorems.hex_70.hex_b6.Thm_GlobalTheory_Pst_DpstMap_charPol_wdPst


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
  GlobalTheory.WeilDeligne
open TensorProduct Module
open GlobalTheory GlobalTheory.Pst GlobalTheory.Pst.QuotLine
namespace GlobalTheory.Pst.QuotLine
theorem _root_.solution {l : ℕ} [Fact l.Prime] (P : LocPrime l) (ι : Om l ≃+* ℂ) {E Ω : Type} [Field E]
    [NumberField E] [Field Ω] [Algebra E Ω] [IsAlgClosure E Ω] {A : ValuationSubring Ω}
    {w : HeightOneSpectrum (𝓞 E)} {O : Type} [CommRing O] [Algebra ℤ_[l] O] [TopologicalSpace O]
    (Bw : LocBridge l E Ω (Dec (F := E) A) O) (h : IsPlaceOver A w) (hj : Induces Bw) {LL L₁ L₂ : FinExt l} {a : ℕ}
    (hb : ∀ (W : Type) [AddCommGroup W] [Module ↥LL.1 W] [Module ℚ_[l] W] [IsScalarTower ℚ_[l] ↥LL.1 W]
      [FiniteDimensional ℚ_[l] W] (ρW : Representation ↥LL.1 ↥(GK Bw.Kw) W),
      Module.rank ↥(MaximalUnramifiedExtension l) (DpstUr P ρW) ≤ finrank ℚ_[l] W)
    (h₁ : L₁.1 ≤ LL.1) (h₂ : L₂.1 ≤ LL.1) (r₁ : ↥(Dec (F := E) A) →* GL (Fin a) ↥L₁.1)
    (c₂ : ↥(Dec (F := E) A) →* GL (Fin 1) ↥L₂.1) (hp₁ : IsPst P (Bw.repE L₁ r₁)) (hp₂ : IsPst P (Bw.repE L₂ c₂))
    (v : Fin a → ↥LL.1) (hv : v ≠ 0)
    (hrel : ∀ g, Matrix.vecMul v (mapRep (IntermediateField.inclusion h₁).toRingHom r₁ g : Matrix (Fin a) (Fin a) ↥LL.1) =
      (mapRep (IntermediateField.inclusion h₂).toRingHom c₂ g : Matrix (Fin 1) (Fin 1) ↥LL.1) 0 0 • v)
    (σ : ↥(Weil h)) :
    (WD.charPol (wdPst P ι Bw h hj (Bw.repE L₂ c₂)) σ).roots ≤ (WD.charPol (wdPst P ι Bw h hj (Bw.repE L₁ r₁)) σ).roots := by
  have hp₁' := enl_isPst P Bw h₁ r₁ hp₁
  have hp₂' := enl_isPst P Bw h₂ c₂ hp₂
  haveI := hp₁'.finite
  haveI := hp₂'.finite
  have k1 := enl_charPol P ι Bw h hj h₁ r₁ hp₁ hp₁' σ
  have k2 := enl_charPol P ι Bw h hj h₂ c₂ hp₂ hp₂' σ
  have k3 := DpstMap.charPol_wdPst P ι Bw h hj (Bw.repE LL (mapRep (IntermediateField.inclusion h₁).toRingHom r₁)) hp₁' σ
  have k4 := DpstMap.charPol_wdPst P ι Bw h hj (Bw.repE LL (mapRep (IntermediateField.inclusion h₂).toRingHom c₂)) hp₂' σ
  have k5 := charpoly_dvd_one_field P ι Bw h hj hb _ _ hp₁' hp₂' v hv hrel σ
  have e1 := k1.symm.trans k3
  have e2 := k2.symm.trans k4
  exact (congrArg Polynomial.roots e2).trans_le
    ((Polynomial.roots.le_of_dvd (LinearMap.charpoly_monic _).ne_zero k5).trans_eq (congrArg Polynomial.roots e1.symm))
end GlobalTheory.Pst.QuotLine
