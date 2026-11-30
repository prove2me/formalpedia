-- Prove2me | solution 1 for PositivityTheory.EqVol.indexEq_of
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T13:10:30.419141+00:00
-- url     : https://prove2.me/submissions/8a08dca4-febf-4b37-bd3b-a4b2a666ba38

import Definitions.hex_47.hex_e1.Def_GroundTheory_GlobalFields_Adele_Topology
import Definitions.hex_0a.hex_ec.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_StrongApproximation_SAOpenStatement
import Definitions.hex_00.hex_01.Def_Development_AutomorphicSpectrum_Proofs_AdelicProofs_RelIndexNeZeroOfIsCompactOfRelOpen
import Definitions.hex_36.hex_09.Def_Development_WeilBound_CoreStatements_EqualVolumeCompactOpens_Master
import Definitions.hex_5e.hex_a1.Def_Development_WeilBound_CoreStatements_EqualVolumeCompactOpens_InclAdInjective
import Theorems.hex_aa.hex_7c.Thm_PositivityTheory_EqVol_coInf
import Theorems.hex_1a.hex_e2.Thm_PositivityTheory_EqVol_mem_conjBy
import Theorems.hex_5b.hex_34.Thm_PositivityTheory_EqVol_coConj
import Theorems.hex_b1.hex_01.Thm_PositivityTheory_EqVol_powerScalar
import Theorems.hex_0c.hex_04.Thm_PositivityTheory_EqVol_diagGL_mem_su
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
import Theorems.hex_62.hex_08.Thm_GroundTheory_Global_residueFieldEquiv_mk
import Theorems.hex_7b.hex_41.Thm_PositivityTheory_EqVol_master
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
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
namespace PositivityTheory.EqVol
theorem _root_.solution (h3 : CoSA) (h4 : Divisible) : IndexEq := by
  intro F E _ _ _ _ _ N c J K hS hK g hg
  let U := UA c J
  have hSU : SUA c J ≤ U := inf_le_left
  let Γ₀ := (suGrp c.toRingHom J).map (diagGL F)
  have hΓ₀ : Γ₀ ≤ SUA c J := by
    rintro _ ⟨γ, hγ, rfl⟩
    exact (diagGL_mem_su c J γ).2 hγ
  have hconj : ∀ (K : Subgroup (GL (Fin N) (Adf F E))) (g : U),
      (K.subgroupOf U).map (MulAut.conj g).toMonoidHom = (conjBy g.1 K).subgroupOf U := fun K g => by
    ext x
    exact (mem_conjBy (G := U)).trans (Subgroup.mem_subgroupOf.trans
      ((mem_conjBy (g := g.1) (x := x.1)).symm.trans Subgroup.mem_subgroupOf.symm))
  have hidx : ∀ A B : Subgroup (GL (Fin N) (Adf F E)), B ≤ SUA c J →
      (A.subgroupOf U ⊓ Γ₀.subgroupOf U).relIndex (B.subgroupOf U ⊓ Γ₀.subgroupOf U) = (rat A).relIndex (rat B) := by
    intro A B hB
    have e : (rat B).map (diagGL F) = B ⊓ Γ₀ := by
      ext x
      constructor
      · rintro ⟨γ, hγ, rfl⟩
        exact ⟨hγ, γ, (diagGL_mem_su c J γ).1 (hB hγ), rfl⟩
      · rintro ⟨hx, γ, -, rfl⟩
        exact ⟨γ, hx, rfl⟩
    have e1 : ∀ C : Subgroup (GL (Fin N) (Adf F E)), C.subgroupOf U ⊓ Γ₀.subgroupOf U = (C ⊓ Γ₀).subgroupOf U :=
      fun C => (Subgroup.comap_inf _ _ _).symm
    rw [e1, e1, Subgroup.relIndex_subgroupOf (inf_le_right.trans (hΓ₀.trans hSU)), rat, Subgroup.relIndex_comap, e,
      ← Subgroup.inf_relIndex_right A, ← Subgroup.inf_relIndex_right (A ⊓ Γ₀)]
    congr 1
    ext x
    simp only [Subgroup.mem_inf]
    tauto
  have hu : IsUnit (J.map (inclAd F E)).det := by
    rw [← RingHom.mapMatrix_apply, ← RingHom.map_det]
    exact hS.2.2.2.1.map _
  have key := master U ((SUA c J).subgroupOf U) (Γ₀.subgroupOf U) {L | ∃ K, IsCO c J K ∧ L = K.subgroupOf U}
    (by rintro _ ⟨K, hK, rfl⟩; exact Subgroup.comap_mono hK.1)
    (by
      rintro _ ⟨K, hK, rfl⟩ _ ⟨K', hK', rfl⟩
      exact ⟨K ⊓ K', (coInf F E N c J K K' hK hK').1, (Subgroup.comap_inf _ _ _).symm⟩)
    (by rintro _ ⟨K, hK, rfl⟩ g; exact ⟨_, coConj F E N c J K hK g.1 g.2, hconj K g⟩)
    (by
      rintro _ ⟨K, hK, rfl⟩ _ ⟨K', hK', rfl⟩
      rw [Subgroup.relIndex_subgroupOf (hK'.1.trans hSU)]
      exact (coInf F E N c J K K' hK hK').2)
    (by
      rintro _ ⟨K, hK, rfl⟩ s hs
      obtain ⟨γ, hγ, k, hk, e⟩ := h3 F E N c J K hS hK s.1 hs
      exact ⟨⟨diagGL F γ, hSU (hΓ₀ ⟨γ, hγ, rfl⟩)⟩, ⟨γ, hγ, rfl⟩, ⟨k, hSU (hK.1 hk)⟩, hk, Subtype.ext e⟩)
    (by
      rintro ⟨_, hx⟩ ⟨γ, hγ, rfl⟩
      have hcl := h4 F E N c J hS hγ
      clear hγ
      induction hcl using Subgroup.closure_induction with
      | mem x hx' =>
        refine Subgroup.subset_closure fun n hn => ?_
        obtain ⟨y, hy, e⟩ := hx' n hn
        exact ⟨⟨diagGL F y, hSU (hΓ₀ ⟨y, hy, rfl⟩)⟩, Subtype.ext (by simp [← e])⟩
      | one =>
        convert Subgroup.one_mem _
        simp
      | mul x y hx' hy' ihx ihy =>
        have mem : ∀ z ∈ Subgroup.closure {x : GL (Fin N) E | ∀ n : ℕ, 0 < n → ∃ y ∈ suGrp c.toRingHom J, y ^ n = x},
            diagGL F z ∈ U := fun z hz => hSU ((diagGL_mem_su c J z).2 ((Subgroup.closure_le _).2 (fun w hw => by
              obtain ⟨y, hy, e⟩ := hw 1 one_pos
              rw [← e, pow_one]; exact hy) hz))
        convert Subgroup.mul_mem _ (ihx (mem x hx')) (ihy (mem y hy')) using 1
        exact Subtype.ext (map_mul _ _ _)
      | inv x hx' ih =>
        have hx2 : diagGL F x ∈ U := by simpa using U.inv_mem hx
        convert Subgroup.inv_mem _ (ih hx2) using 1
        exact Subtype.ext (map_inv _ _))
    (by
      intro g
      obtain ⟨n, hn, z, hz, hzc, s, hs, e⟩ := powerScalar _ N _ _ hu g.1 g.2
      exact ⟨n, hn, ⟨z, hz⟩, Subgroup.mem_center_iff.2 fun x => Subtype.ext (Subgroup.mem_center_iff.1 hzc x.1),
        ⟨s, hs.1⟩, hs, Subtype.ext e⟩)
    _ ⟨K, hK, rfl⟩ ⟨g, hg⟩
  have hK' := coConj F E N c J K hK g hg
  rw [hconj, hidx _ _ hK'.1, hidx _ _ hK.1] at key
  exact key
end PositivityTheory.EqVol
