-- Prove2me | solution 1 for GlobalTheory.DblStabSkew.isCompact_of_isStab_dbl
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T17:54:07.96984+00:00
-- url     : https://prove2.me/submissions/a60f66a8-9011-4e00-b41e-b54cead0bd55

import Mathlib
import Definitions.hex_52.hex_3c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SiegelWeilAnisotropicHermitian
import Definitions.hex_03.hex_e3.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CTSmallCone
import Definitions.hex_ae.hex_73.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsCuspW
import Definitions.hex_3f.hex_70.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsRegFamConst
import Definitions.hex_84.hex_44.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__SiegelEisensteinDoubled_03f092312831c73b
import Definitions.hex_25.hex_34.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__SiegelWeilAnisotropicHermitian_e6c9af4f652c6ec5
import Definitions.hex_0f.hex_c9.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsCompactOfIsStabSkew
import Definitions.hex_73.hex_0f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DoublingStabilizerCompact
import Theorems.hex_80.hex_2c.Thm_Formalism_FrobeniusOrbits_Cond_emb
import Theorems.hex_fc.hex_35.Thm_GlobalTheory_DblUnfoldCont_isCartan_dbl
import Theorems.hex_f8.hex_d1.Thm_GlobalTheory_DblUnfoldCont_isCompact_of_isStab_skew
import Theorems.hex_7e.hex_86.Thm_GlobalTheory_DblUnfoldCont_smul_blkMat
import Theorems.hex_e0.hex_2e.Thm_GlobalTheory_LFun_IsSatVecU_map
import Theorems.hex_23.hex_15.Thm_GlobalTheory_Orb_IsRegSS_map
import Theorems.hex_49.hex_4a.Thm_GlobalTheory_Published_HasseNorm_cm
import Theorems.hex_be.hex_9c.Thm_GlobalTheory_Published_HeckeTateFunctionalEquation_cm
import Theorems.hex_fc.hex_7d.Thm_GlobalTheory_RestrMeas_IsHaarProd_map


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
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK
open GlobalTheory.Doubling
noncomputable section
open GlobalTheory GlobalTheory.DblStabSkew
namespace GlobalTheory.DblStabSkew
theorem _root_.solution : GlobalTheory.ThK.KP → ∀ (F E : Type) [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] (σ : E →ₐ[F] E) (B : Base F E),
    B.IsGood σ → ∀ (n r s : ℕ) (W : Spc F E n), W.IsSkew σ B r s →
    ∀ W₂ : Spc F E (n + n), W₂.J = dblGram finSumFinEquiv W.J → W₂.L = sumLat finSumFinEquiv W.L W.L →
    (∀ w, W₂.θ w = blkMat finSumFinEquiv (W.θ w) (-W.θ w)) →
    ∀ K : Subgroup (UA σ W₂.J), IsStab B K → IsCompact (K : Set (UA σ W₂.J)) := by
  intro _ F E _ _ _ _ _ σ B hB n r s W hW W₂ hJ hL hθ K hK
  have hL₂ : W₂.L.IsLattice E := by rw [hL]; haveI : Submodule.IsLattice E W.L := hW.lat; infer_instance
  have hθ₂ : ∀ w, IsCartan (Complex.I • W₂.J.map (B.emb w).1) (W₂.θ w) := by
    intro w
    rw [hθ w, hJ, dblGram, blkMat_map _ _ (map_zero _), Matrix.map_neg _ (map_neg _), GlobalTheory.DblUnfoldCont.smul_blkMat, smul_neg]
    exact GlobalTheory.DblUnfoldCont.isCartan_dbl _ _ (hW.cartan w)
  exact GlobalTheory.DblUnfoldCont.isCompact_of_isStab_skew hB.cm B W₂ hL₂ hθ₂ hK
end GlobalTheory.DblStabSkew
