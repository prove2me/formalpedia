-- Prove2me | solution 1 for PositivityTheory.EqVol.hatCompactOpen
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-29T12:52:03.794738+00:00
-- url     : https://prove2.me/submissions/852cc9ac-eea5-4941-9767-606d4b732844

import Definitions.hex_07.hex_c1.Def_GroundTheory_GlobalFields_Adele_Compact
import Definitions.hex_20.hex_d0.Def_Development_WeilBound_CoreStatements_EqualVolumeCompactOpens_DiagMulVecTmul
import Definitions.hex_9b.hex_32.Def_Development_WeilBound_CoreStatements_EqualVolumeCompactOpens_ExistsDualBasis
import Theorems.hex_be.hex_92.Thm_PositivityTheory_EqVol_exists_dualBasis
import Theorems.hex_ee.hex_ca.Thm_PositivityTheory_EqVol_coordR_add
import Theorems.hex_9b.hex_98.Thm_PositivityTheory_EqVol_coordR_zero
import Theorems.hex_68.hex_20.Thm_PositivityTheory_EqVol_coordR_tmul
import Theorems.hex_48.hex_0a.Thm_PositivityTheory_EqVol_pi_induction
import Theorems.hex_18.hex_be.Thm_PositivityTheory_EqVol_eq_sum_coordR
import Theorems.hex_97.hex_ba.Thm_PositivityTheory_EqVol_coordR_hat
import Theorems.hex_bc.hex_05.Thm_GroundTheory_Automorphic_conj_conj
import Theorems.hex_00.hex_9b.Thm_GroundTheory_Global_IdeleGroup_coe_finiteEmbedding
import Theorems.hex_16.hex_4a.Thm_GroundTheory_Global_IdeleGroup_coe_finiteProj
import Theorems.hex_04.hex_92.Thm_GroundTheory_Global_IdeleGroup_coe_finiteProj_diagonal
import Theorems.hex_4e.hex_63.Thm_GroundTheory_Global_IdeleGroup_coe_infiniteEmbedding
import Theorems.hex_f3.hex_08.Thm_GroundTheory_Global_IdeleGroup_coe_infiniteProj
import Theorems.hex_cb.hex_99.Thm_GroundTheory_Global_IdeleGroup_coe_infiniteProj_diagonal
import Theorems.hex_a4.hex_30.Thm_GroundTheory_Global_IdeleGroup_finiteAdeleSingle_apply_self
import Theorems.hex_01.hex_52.Thm_GroundTheory_Global_IdeleGroup_finiteProj_finiteEmbedding
import Theorems.hex_75.hex_53.Thm_GroundTheory_Global_IdeleGroup_finiteUnitsEquiv_apply
import Theorems.hex_c6.hex_e8.Thm_GroundTheory_Global_IdeleGroup_infiniteProj_infiniteEmbedding
import Theorems.hex_df.hex_db.Thm_GroundTheory_Global_IdeleGroup_prodRestrictedEquiv_apply_fst
import Theorems.hex_13.hex_87.Thm_GroundTheory_Global_IdeleGroup_prodRestrictedEquiv_apply_snd
import Theorems.hex_58.hex_1c.Thm_GroundTheory_Global_RestrictedProduct_continuousUnitsEquiv_apply
import Theorems.hex_98.hex_b7.Thm_GroundTheory_Global_isOpen_integralFiniteAdeles
import Theorems.hex_f8.hex_e1.Thm_GroundTheory_Global_mem_integralFiniteAdeles
import Theorems.hex_62.hex_08.Thm_GroundTheory_Global_residueFieldEquiv_mk
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GroundTheory.Automorphic.conj_conj
attribute [local simp] GroundTheory.Global.IdeleGroup.coe_finiteEmbedding
attribute [local simp] GroundTheory.Global.IdeleGroup.coe_finiteProj
attribute [local simp] GroundTheory.Global.IdeleGroup.coe_finiteProj_diagonal
attribute [local simp] GroundTheory.Global.IdeleGroup.coe_infiniteEmbedding
attribute [local simp] GroundTheory.Global.IdeleGroup.coe_infiniteProj
attribute [local simp] GroundTheory.Global.IdeleGroup.coe_infiniteProj_diagonal
attribute [local simp] GroundTheory.Global.IdeleGroup.finiteAdeleSingle_apply_self
attribute [local simp] GroundTheory.Global.IdeleGroup.finiteProj_finiteEmbedding
attribute [local simp] GroundTheory.Global.IdeleGroup.finiteUnitsEquiv_apply
attribute [local simp] GroundTheory.Global.IdeleGroup.infiniteProj_infiniteEmbedding
attribute [local simp] GroundTheory.Global.IdeleGroup.prodRestrictedEquiv_apply_fst
attribute [local simp] GroundTheory.Global.IdeleGroup.prodRestrictedEquiv_apply_snd
attribute [local simp] GroundTheory.Global.RestrictedProduct.continuousUnitsEquiv_apply
attribute [local simp] GroundTheory.Global.residueFieldEquiv_mk



set_option autoImplicit false
noncomputable section
open PositivityTheory PositivityTheory.EqVol
open Matrix NumberField IsDedekindDomain GlobalTheory.CompanionTheory.Ar.Cmp
open scoped TensorProduct
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] {N : ℕ}
namespace PositivityTheory.EqVol
theorem _root_.solution : HatCompactOpen := by
  intro F E _ _ _ _ _ N Λ hΛ
  obtain ⟨k, y, l, hy, hl, hsum⟩ := exists_dualBasis (F := F) hΛ
  haveI : ContinuousAdd (Adf F E) := IsModuleTopology.toContinuousAdd (FiniteAdeleRing (𝓞 F) F) (Adf F E)
  have hsmul : ∀ j (r : FiniteAdeleRing (𝓞 F) F) (z : Fin N → Adf F E),
      coordR (l j) (FiniteAdeleRing (𝓞 F) F) (r • z) = r * coordR (l j) (FiniteAdeleRing (𝓞 F) F) z := by
    intro j r z
    induction z using pi_induction with
    | h0 => simp [coordR_zero]
    | h1 a x =>
      have hz : r • (fun i => a ⊗ₜ[F] x i) = fun i => (r * a) ⊗ₜ[F] x i := by
        funext i
        simp [TensorProduct.smul_tmul']
      rw [hz, coordR_tmul, coordR_tmul, mul_smul_comm]
    | h2 u v hu hv => rw [smul_add, coordR_add, coordR_add, hu, hv, mul_add]
  let Φ : (Fin N → Adf F E) →ₗ[FiniteAdeleRing (𝓞 F) F] (Fin k → FiniteAdeleRing (𝓞 F) F) :=
    { toFun := fun z j => coordR (l j) (FiniteAdeleRing (𝓞 F) F) z
      map_add' := fun u v => by
        funext j
        exact coordR_add _ u v
      map_smul' := fun r z => by
        funext j
        exact hsmul j r z }
  have hΦ : Continuous Φ := IsModuleTopology.continuous_of_linearMap Φ
  let Ψ : (Fin k → FiniteAdeleRing (𝓞 F) F) → (Fin N → Adf F E) := fun a => ∑ j, fun i => a j ⊗ₜ[F] y j i
  have hΨ : Continuous Ψ := by
    apply continuous_finset_sum
    intro j _
    apply continuous_pi
    intro i
    have he : (fun a : Fin k → FiniteAdeleRing (𝓞 F) F => a j ⊗ₜ[F] y j i) =
        fun a => a j • ((1 : FiniteAdeleRing (𝓞 F) F) ⊗ₜ[F] y j i : Adf F E) := by
      funext a
      rw [TensorProduct.smul_tmul', smul_eq_mul, mul_one]
    rw [he]
    exact Continuous.smul (continuous_apply (A := fun _ : Fin k => FiniteAdeleRing (𝓞 F) F) j)
      (continuous_const (y := ((1 : FiniteAdeleRing (𝓞 F) F) ⊗ₜ[F] y j i : Adf F E)))
  have hΨΦ : ∀ z, Ψ (Φ z) = z := fun z => (eq_sum_coordR hsum z).symm
  have hmemΨ : ∀ a : Fin k → FiniteAdeleRing (𝓞 F) F,
      (∀ j, a j ∈ GroundTheory.Global.integralFiniteAdeles (𝓞 F) F) → Ψ a ∈ hatLat F Λ.toAddSubgroup := by
    intro a ha
    refine AddSubgroup.sum_mem _ (fun j _ => AddSubgroup.subset_closure ⟨a j, ?_, y j, hy j, rfl⟩)
    exact GroundTheory.Global.mem_integralFiniteAdeles.1 (ha j)
  have hset : (hatLat F Λ.toAddSubgroup : Set (Fin N → Adf F E)) =
      Φ ⁻¹' (Set.univ.pi fun _ => (GroundTheory.Global.integralFiniteAdeles (𝓞 F) F : Set _)) := by
    ext z
    constructor
    · intro hz j _
      exact coordR_hat (hl j) hz
    · intro hz
      rw [← hΨΦ z]
      exact hmemΨ _ (fun j => hz j (Set.mem_univ j))
  have hset2 : (hatLat F Λ.toAddSubgroup : Set (Fin N → Adf F E)) =
      Ψ '' (Set.univ.pi fun _ => (GroundTheory.Global.integralFiniteAdeles (𝓞 F) F : Set _)) := by
    ext z
    constructor
    · intro hz
      rw [hset] at hz
      exact ⟨Φ z, hz, hΨΦ z⟩
    · rintro ⟨a, ha, rfl⟩
      exact hmemΨ a (fun j => ha j (Set.mem_univ j))
  constructor
  · rw [hset2]
    exact (isCompact_univ_pi fun _ => GroundTheory.Global.isCompact_integralFiniteAdeles F).image hΨ
  · rw [hset]
    exact (isOpen_set_pi Set.finite_univ fun _ _ => GroundTheory.Global.isOpen_integralFiniteAdeles).preimage hΦ
end PositivityTheory.EqVol
