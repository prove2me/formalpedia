-- Prove2me | solution 1 for GlobalTheory.ThK.SkewChain.skew_step
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-06T05:02:40.203354+00:00
-- url     : https://prove2.me/submissions/07774c07-3a83-4cb9-a316-de9b4583b670

import Mathlib
import Definitions.hex_df.hex_e4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_UnipParLeUnipFlag
import Definitions.hex_86.hex_2b.Def_Development_AbelianVarietyTheory_Definitions_Foundations_ConstTermOnMulLeftOfNormalizer
import Definitions.hex_51.hex_00.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MemThInt
import Definitions.hex_82.hex_b2.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HasConstTermConst
import Definitions.hex_fd.hex_07.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsotropicPlaneComplementIdeal
import Definitions.hex_3d.hex_01.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SkewChain
import Theorems.hex_a2.hex_02.Thm_GlobalTheory_ThK_Relat_exists_adapted


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped TensorProduct NNReal Matrix
open NumberField IsDedekindDomain MeasureTheory Filter Topology Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK GlobalTheory.ThK.DescB GlobalTheory.ThK.FlagCT GlobalTheory.ThK.FlagPar
noncomputable section
open GlobalTheory GlobalTheory.ThK GlobalTheory.ThK.SkewChain
open GlobalTheory.ThK.TowerInt
namespace GlobalTheory.ThK.SkewChain
theorem _root_.solution {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] {σ : E →ₐ[F] E}
    {B : Base F E} (hB : B.IsGood σ) {m m₁ r s : ℕ} {Y Z : Spc F E m} {Y₁ : Spc F E m₁}
    {P : Plane E m m₁} (h : (reJ Y Z).IsSkew σ B r s) (hP : IsIsoPlane σ B P Y Y₁) :
    ∃ (Z₁ : Spc F E m₁) (r₁ s₁ : ℕ), (reJ Y₁ Z₁).IsSkew σ B r₁ s₁ := by
  obtain ⟨_, Z₁, _, _, hsk, _⟩ := GlobalTheory.ThK.Relat.exists_adapted hB h hP
  exact ⟨Z₁, _, _, hsk⟩
end GlobalTheory.ThK.SkewChain
