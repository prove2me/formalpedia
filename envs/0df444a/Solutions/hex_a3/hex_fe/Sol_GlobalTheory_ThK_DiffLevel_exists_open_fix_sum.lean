-- Prove2me | solution 1 for GlobalTheory.ThK.DiffLevel.exists_open_fix_sum
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-16T09:24:52.03051+00:00
-- url     : https://prove2.me/submissions/8dc61a38-0ac4-43f2-bf13-1750e5d7a2d1

import Mathlib
import Definitions.hex_52.hex_3c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SiegelWeilAnisotropicHermitian
import Definitions.hex_03.hex_e3.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CTSmallCone
import Definitions.hex_12.hex_7f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ToGAdMat
import Definitions.hex_c9.hex_b8.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsPairOfIsTriple
import Definitions.hex_d7.hex_02.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SchwartzFactorizableApproximationStatement
import Definitions.hex_21.hex_da.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MatchedPairAnisotropicThetaReal
import Theorems.hex_b6.hex_0d.Thm_Formalism_MainNotions_Lnk_Mod_hf
import Theorems.hex_7a.hex_5a.Thm_GlobalTheory_GaugeEx_HermMod_Scales_id
import Theorems.hex_a8.hex_b2.Thm_GlobalTheory_HkB_LocSplit_map
import Theorems.hex_5b.hex_cf.Thm_GlobalTheory_IsGradedMap_id
import Theorems.hex_e0.hex_2e.Thm_GlobalTheory_LFun_IsSatVecU_map
import Theorems.hex_e2.hex_f1.Thm_GlobalTheory_OddRank_vac
import Theorems.hex_23.hex_15.Thm_GlobalTheory_Orb_IsRegSS_map
import Theorems.hex_fc.hex_7d.Thm_GlobalTheory_RestrMeas_IsHaarProd_map
import Theorems.hex_9c.hex_3d.Thm_GlobalTheory_SqZero_UnitInChart_map
import Theorems.hex_3d.hex_d0.Thm_GlobalTheory_T_exists_open_subgroup_fixing_pure_tensor
import Theorems.hex_02.hex_ef.Thm_ReciprocityTheory_L2DbarEstimates_Ck_d


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped TensorProduct NNReal Matrix ContDiff
open NumberField IsDedekindDomain MeasureTheory Filter Topology Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK GlobalTheory.ThK.SquareIntegrability
noncomputable section
open GlobalTheory GlobalTheory.ThK GlobalTheory.ThK.DiffLevel
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] {σ : E →ₐ[F] E}
namespace GlobalTheory.ThK.DiffLevel
theorem _root_.solution (hK : KP) (B : Base F E) {n d : ℕ} {X : Spc F E n} {W : Spc F E d} {M : Model σ X W}
    {χX χW : Chr F E} {om : Rep σ X W} {r s r' s' : ℕ} (hP : IsPair B M χX χW om r s r' s') (T : Finset (Pl F)) {m : ℕ}
    (f : Fin m → SInf F (Fin n × Fin d)) (φ : Fin m → ∀ v : Pl F, (Fin n × Fin d → Fv F v) → ℂ)
    (hSB : ∀ i v, φ i v ∈ SB (Fin n × Fin d → Fv F v)) (hT : ∀ i, ∀ v ∉ T, φ i v = M.vac v) :
    ∃ U : Subgroup (UA σ W.J), IsOpen (U : Set (UA σ W.J)) ∧ ∀ k ∈ U,
      (mat k).map (Algebra.TensorProduct.map (fstA F) (AlgHom.id F E)) = 1 →
        om (1, k) (∑ i, pure (f i) (φ i)) = ∑ i, pure (f i) (φ i) := by
  have hev : ∀ i, ∀ᶠ v in cofinite, φ i v = M.vac v := fun i =>
    Filter.eventually_cofinite.2 (T.finite_toSet.subset fun v hv => by
      by_contra h
      exact hv (hT i v h))
  have hex := fun i => GlobalTheory.T.exists_open_subgroup_fixing_pure_tensor F E σ B n d X W M χX χW om r s r' s' hK hP (f i) (φ i) (hSB i) (hev i)
  choose U hU hfix using hex
  refine ⟨⨅ i, U i, ?_, fun k hk hf => ?_⟩
  · rw [Subgroup.coe_iInf]
    exact isOpen_iInter_of_finite hU
  · rw [map_sum]
    exact Finset.sum_congr rfl fun i _ => hfix i k (Subgroup.mem_iInf.1 hk i) hf
end GlobalTheory.ThK.DiffLevel
