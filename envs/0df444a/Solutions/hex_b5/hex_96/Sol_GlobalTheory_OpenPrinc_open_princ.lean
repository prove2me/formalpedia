-- Prove2me | solution 1 for GlobalTheory.OpenPrinc.open_princ
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-16T12:44:07.16148+00:00
-- url     : https://prove2.me/submissions/2ca5c7c4-af70-44fc-afdc-4ff0ca52f0e4

import Mathlib
import Definitions.hex_8b.hex_a5.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_StdLvPr
import Definitions.hex_3a.hex_7f.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_StepLevelContainsDeepCongruenceAtBadPrime
import Definitions.hex_3f.hex_f5.Def_Formalism_SatakeDualWeyl_KpqSubgroupCompact
import Definitions.hex_44.hex_2f.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsNatMulIntegralAlt
import Definitions.hex_7a.hex_9f.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_OpenCongruenceSubgroupPreservesPrincipalLattice
import Theorems.hex_49.hex_7b.Thm_GlobalTheory_OpenPrinc_close_of_open
import Theorems.hex_9f.hex_d3.Thm_GlobalTheory_OpenPrinc_loc_entries
import Theorems.hex_22.hex_0d.Thm_GlobalTheory_OpenPrinc_glob_eq
import Theorems.hex_45.hex_6a.Thm_GlobalTheory_OpenPrinc_tendsto_fact_tens
import Theorems.hex_ec.hex_b9.Thm_Formalism_L2_Col_rlt_isCompact_intAf
import Theorems.hex_af.hex_79.Thm_Formalism_L2_Ker_U_eq
import Theorems.hex_0d.hex_df.Thm_Formalism_LT_TorsProof_one_mem
import Theorems.hex_7f.hex_fe.Thm_Formalism_UG_Final_KpqSubgroupCompact
import Theorems.hex_db.hex_ab.Thm_Formalism_UG_P_afsplitC_prV
import Theorems.hex_da.hex_63.Thm_Formalism_UG_P_afsplitU_coe
import Theorems.hex_bd.hex_ff.Thm_Formalism_UG_P_afsplitU_inv_coe
import Theorems.hex_a2.hex_28.Thm_Formalism_UG_P_afsplitU_mem
import Theorems.hex_dd.hex_fe.Thm_Formalism_UG_P_afsplit_IE_int


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.MainNotions Formalism.L2.Col Formalism.L2.DIV Formalism.L2.Ker Formalism.UG Formalism.L2.Forms GlobalTheory.Mem GlobalTheory.Mem.Chr GlobalTheory.Mem.Col2 GlobalTheory.Mem.Col2.TC Matrix
open scoped TensorProduct
open GlobalTheory GlobalTheory.OpenPrinc
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]
attribute [local instance] rlt_top rlt_topRing
namespace GlobalTheory.OpenPrinc
theorem _root_.solution {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]
    (σ : E →ₐ[F] E) {n : ℕ} (J : Matrix (Fin n) (Fin n) E) {T f : ℕ}
    {bad : Set (HeightOneSpectrum (𝓞 F))} (S : Formalism.L2.Forms.StepLevel F E σ J T f bad)
    (v : HeightOneSpectrum (𝓞 F)) :
    ∃ N : ℕ, 0 < N ∧ ∀ x : GL (Fin n) (E ⊗[F] v.adicCompletion F), x ∈ levelVL σ J v S.Lb →
      (∀ y ∈ Formalism.L2.Herm.locL v S.Lb, ∃ z ∈ Formalism.L2.Herm.locL v S.Lb,
        (x : Matrix (Fin n) (Fin n) (E ⊗[F] v.adicCompletion F)) *ᵥ y - y =
          (N : E ⊗[F] v.adicCompletion F) • z) → x ∈ S.Uloc v := by
  obtain ⟨M, hM, hU⟩ := close_of_open _ (rlt_isCompact_intAf (F := F) (E := E)) tendsto_fact_tens
    (UPts σ J (FiniteAdeleRing (𝓞 F) F)) S.U S.U_open
  obtain ⟨d, hd, hL⟩ := loc_entries v S.Lb S.Lb_fin S.Lb_span
  refine ⟨d * M, Nat.pos_of_ne_zero (mul_ne_zero hd hM), fun x hx hc => ?_⟩
  have hxi : ∀ y ∈ Formalism.L2.Herm.locL v S.Lb,
      ((x⁻¹ : GL (Fin n) (E ⊗[F] v.adicCompletion F)) : Matrix (Fin n) (Fin n) (E ⊗[F] v.adicCompletion F)) *ᵥ y
        ∈ Formalism.L2.Herm.locL v S.Lb := fun y hy =>
    (((levelVL σ J v S.Lb).inv_mem hx).2 y).1 hy
  obtain ⟨A, hA, hxA⟩ := hL M x hc
  obtain ⟨B, hB, hxB⟩ := hL M ((x⁻¹ : GL (Fin n) (E ⊗[F] v.adicCompletion F)) : Matrix _ _ _) (by
    intro y hy
    obtain ⟨z, hz, e⟩ := hc y hy
    refine ⟨_, Submodule.neg_mem _ (hxi z hz), ?_⟩
    rw [smul_neg, ← Matrix.mulVec_smul, ← e, Matrix.mulVec_sub, Matrix.mulVec_mulVec, Units.inv_mul,
      Matrix.one_mulVec, neg_sub])
  have hX : Formalism.UG.P.afsplitU v x 1 ∈ S.U := by
    refine hU _ (Formalism.UG.P.afsplitU_mem v σ J x 1 hx.1 (Subgroup.one_mem _))
      (A.map (Formalism.UG.P.afsplitIE v)) (B.map (Formalism.UG.P.afsplitIE v))
      (fun i j => Formalism.UG.P.afsplit_IE_int v _ (hA i j))
      (fun i j => Formalism.UG.P.afsplit_IE_int v _ (hB i j)) ?_ ?_
    · rw [Formalism.UG.P.afsplitU_coe, hxA, Units.val_one, glob_eq]
    · rw [Formalism.UG.P.afsplitU_inv_coe, hxB, inv_one, Units.val_one, glob_eq]
  have h := ((S.U_eq _).1 hX).2 v
  have e : bc (prV v) (Formalism.UG.P.afsplitU v x 1) = x := by
    apply Units.ext
    have := Formalism.UG.P.afsplitC_prV v (x : Matrix (Fin n) (Fin n) (E ⊗[F] v.adicCompletion F))
      ((1 : GL (Fin n) (E ⊗[F] FiniteAdeleRing (𝓞 F) F)) : Matrix _ _ _)
    rw [← Formalism.UG.P.afsplitU_coe] at this
    exact this
  rwa [e] at h
end GlobalTheory.OpenPrinc
