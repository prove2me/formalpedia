-- Prove2me | solution 1 for PositivityTheory.EqVol.coSA
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-29T12:35:28.607184+00:00
-- url     : https://prove2.me/submissions/2c3b431c-a31a-4896-96c6-fc2a6b759ba8

import Definitions.hex_47.hex_e1.Def_GroundTheory_GlobalFields_Adele_Topology
import Definitions.hex_0a.hex_ec.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_StrongApproximation_SAOpenStatement
import Definitions.hex_00.hex_01.Def_Development_AutomorphicSpectrum_Proofs_AdelicProofs_RelIndexNeZeroOfIsCompactOfRelOpen
import Definitions.hex_36.hex_09.Def_Development_WeilBound_CoreStatements_EqualVolumeCompactOpens_Master
import Definitions.hex_5e.hex_a1.Def_Development_WeilBound_CoreStatements_EqualVolumeCompactOpens_InclAdInjective
import Theorems.hex_92.hex_df.Thm_PositivityTheory_EqVol_topRing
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
theorem _root_.solution (h : ReciprocityTheory.ChartRestriction.G.SA.SAOpenStatement) : CoSA := by
  intro F E _ _ _ _ _ N c J K ⟨h2, hc, hJ, hu, he⟩ ⟨hK, _, O, hO, eO⟩ s hs
  have := (topRing F E).1
  have hm : IsModuleTopology (FiniteAdeleRing (𝓞 F) F) (Adf F E) := ⟨rfl⟩
  have hdet : ∀ g ∈ SUA c J, (g : Matrix (Fin N) (Fin N) (Adf F E)).det = 1 := fun g hg =>
    congrArg Units.val (show Matrix.GeneralLinearGroup.det g = 1 from hg.2)
  have hSU : ∀ g ∈ SUA c J, (g : Matrix (Fin N) (Fin N) (Adf F E)) ∈
      ReciprocityTheory.ChartRestriction.G.SA.SU (ReciprocityTheory.ChartRestriction.G.SA.sigA c) (J.map (ReciprocityTheory.ChartRestriction.G.SA.inclA F E)) :=
    fun g hg => ⟨hdet g hg, hg.1⟩
  have hinv : ∀ g ∈ SUA c J, ((g⁻¹ : GL (Fin N) (Adf F E)) : Matrix (Fin N) (Fin N) (Adf F E)) =
      (g : Matrix (Fin N) (Fin N) (Adf F E)).adjugate := fun g hg => by
    rw [Matrix.coe_units_inv, Matrix.inv_def, hdet g hg]; simp
  obtain ⟨W, hW, rfl⟩ := Units.isInducing_embedProduct.isOpen_iff.1 hO
  obtain ⟨γ, hγ, _, ⟨k, hk, rfl⟩, e⟩ := h F E c h2 hc N J hJ hu he (Units.val '' (K : Set (GL (Fin N) (Adf F E))))
    (by rintro _ ⟨k, hk, rfl⟩; exact hSU k (hK hk)) ⟨1, K.one_mem, rfl⟩
    (by rintro _ ⟨a, ha, rfl⟩ _ ⟨b, hb, rfl⟩; exact ⟨a * b, K.mul_mem ha hb, rfl⟩)
    (by rintro _ ⟨a, ha, rfl⟩; exact ⟨a⁻¹, K.inv_mem ha, Matrix.coe_units_inv a⟩)
    ⟨(fun M => (M, MulOpposite.op M.adjugate)) ⁻¹' W,
      hW.preimage (continuous_id.prodMk (MulOpposite.continuous_op.comp continuous_id.matrix_adjugate)), by
        ext M
        constructor
        · rintro ⟨h1, h3⟩
          let g : GL (Fin N) (Adf F E) := Matrix.nonsingInvUnit M (by rw [h3.1]; exact isUnit_one)
          have hg : g ∈ SUA c J := ⟨h3.2, Units.ext h3.1⟩
          refine ⟨g, eO.le ⟨?_, hg⟩, rfl⟩
          show ((g : Matrix (Fin N) (Fin N) (Adf F E)), MulOpposite.op ((g⁻¹ : GL (Fin N) (Adf F E)) : Matrix _ _ _)) ∈ W
          rw [hinv g hg]
          exact h1
        · rintro ⟨g, hg, rfl⟩
          refine ⟨?_, hSU g (hK hg)⟩
          have h1 : ((g : Matrix (Fin N) (Fin N) (Adf F E)),
            MulOpposite.op ((g⁻¹ : GL (Fin N) (Adf F E)) : Matrix _ _ _)) ∈ W := (eO.ge hg).1
          rwa [hinv g (hK hg)] at h1⟩ s (hSU s hs)
  exact ⟨Matrix.nonsingInvUnit γ (by rw [hγ.1]; exact isUnit_one), ⟨hγ.2, Units.ext hγ.1⟩, k, hk, Units.ext e⟩
end PositivityTheory.EqVol
