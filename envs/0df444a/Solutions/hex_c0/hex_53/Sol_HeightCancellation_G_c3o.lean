-- Prove2me | solution 1 for HeightCancellation.G.c3o
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-04T12:54:04.572673+00:00
-- url     : https://prove2.me/submissions/6eb31d53-26e6-49a3-b157-3319a4492b34

import Definitions.hex_06.hex_83.Def_Development_WeilBound_CoreStatements_JacobiBlockDeterminants_ExistsColFrame
import Definitions.hex_15.hex_38.Def_Development_WeilBound_CoreStatements_JacobiBlockDeterminants_DetInvNe
import Theorems.hex_fd.hex_73.Thm_HeightCancellation_G_bmul
import Theorems.hex_92.hex_99.Thm_HeightCancellation_G_bd_ct
import Theorems.hex_13.hex_59.Thm_HeightCancellation_G_tri_rev
import Theorems.hex_b9.hex_05.Thm_HeightCancellation_G_det_rev
import Theorems.hex_ba.hex_9d.Thm_HeightCancellation_G_det_inv_ne
import Theorems.hex_27.hex_6f.Thm_HeightCancellation_G_det_col
import Theorems.hex_8a.hex_91.Thm_HeightCancellation_G_inv_diag
import Theorems.hex_95.hex_6e.Thm_HeightCancellation_G_rev_mul
import Theorems.hex_0a.hex_ec.Thm_HeightCancellation_G_tinv_mul
import Theorems.hex_1c.hex_a8.Thm_HeightCancellation_G_bdA
import Theorems.hex_c2.hex_d0.Thm_HeightCancellation_G_flagO
import Theorems.hex_ed.hex_5e.Thm_HeightCancellation_G_frame_up
import Theorems.hex_ce.hex_60.Thm_GlobalTheory_AmpleLocal_Sc_mul
import Theorems.hex_25.hex_37.Thm_GlobalTheory_Cartier_IsRegularFn_mul
import Theorems.hex_72.hex_39.Thm_GlobalTheory_CompanionTheory_Ar_CxVal_inv
import Theorems.hex_1e.hex_66.Thm_GlobalTheory_CompanionTheory_Ar_Flat_ZUnit_inv
import Theorems.hex_45.hex_66.Thm_GlobalTheory_CompanionTheory_Ar_PB_IsBlockDiag_det_eq_blocks
import Theorems.hex_80.hex_03.Thm_GlobalTheory_CompanionTheory_Ar_PB_IsBlockDiag_inv
import Theorems.hex_a3.hex_99.Thm_GlobalTheory_CompanionTheory_Ar_PB_IsBlockDiag_mul
import Theorems.hex_de.hex_c4.Thm_GlobalTheory_CompanionTheory_Ar_PB_VertClose_symm
import Theorems.hex_0e.hex_9d.Thm_GlobalTheory_CompanionTheory_Ar_PB_omBundle_dualFrame
import Theorems.hex_85.hex_47.Thm_GlobalTheory_CompanionTheory_Ar_PB_omEmb_strictMono
import Theorems.hex_6c.hex_e0.Thm_GlobalTheory_CompanionTheory_Ar_RootHt_ArchB_val_inv
import Theorems.hex_fc.hex_bf.Thm_GlobalTheory_CompanionTheory_Ar_SecNorm_mul
import Theorems.hex_31.hex_60.Thm_GlobalTheory_FormalPoint_IsPointOf_mul
import Theorems.hex_17.hex_9b.Thm_GlobalTheory_GeneratorLaw_Rep_inv
import Theorems.hex_87.hex_ea.Thm_GlobalTheory_GeneratorLaw_Rep_mul
import Theorems.hex_5d.hex_fc.Thm_GlobalTheory_HasQExpansion_mul
import Theorems.hex_d8.hex_43.Thm_GlobalTheory_HasUnitLeadingExpansion_mul
import Theorems.hex_ea.hex_23.Thm_GlobalTheory_IsBicharacter_mul
import Theorems.hex_5b.hex_cf.Thm_GlobalTheory_IsGradedMap_id
import Theorems.hex_b5.hex_44.Thm_GlobalTheory_MulPull_HasGen_inv
import Theorems.hex_5e.hex_23.Thm_GlobalTheory_MulPull_HasGen_mul
import Theorems.hex_a3.hex_0d.Thm_GlobalTheory_MulSplit_Descends_injective
import Theorems.hex_65.hex_eb.Thm_GlobalTheory_MulSplit_IsG_mul
import Theorems.hex_88.hex_17.Thm_GlobalTheory_PairingLevels_Rep_inv
import Theorems.hex_90.hex_c2.Thm_GlobalTheory_PairingLevels_Rep_mul
import Theorems.hex_5c.hex_2d.Thm_GlobalTheory_SepPoints_SameGerms_symm
import Theorems.hex_f5.hex_be.Thm_GlobalTheory_UU_IsWt_inv
import Theorems.hex_32.hex_da.Thm_GlobalTheory_UU_IsWt_mul
import Theorems.hex_fe.hex_f5.Thm_GlobalTheory_UnifCompare_injective
import Theorems.hex_eb.hex_6a.Thm_GlobalTheory_WeilMul_CommV_mul
import Theorems.hex_04.hex_53.Thm_HeightCancellation_G_grNorm_of
import Theorems.hex_f0.hex_40.Thm_HeightCancellation_G_gram_pull
import Theorems.hex_56.hex_9b.Thm_HeightCancellation_G_val_inv
import Theorems.hex_7f.hex_4e.Thm_ReciprocityTheory_ChartRestriction_G_DVR_tie
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_1e.hex_5c.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_val_inv
import Theorems.hex_cb.hex_05.Thm_ReciprocityTheory_ChartRestriction_G_H1_SquareUnits_UnitAt_mul


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
noncomputable section
open HeightCancellation HeightCancellation.G
open AlgebraicGeometry CategoryTheory NumberField Matrix
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.Semi GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.PB
open SquareStatements.Sing
open scoped ComplexOrder
namespace HeightCancellation.G
theorem _root_.solution : GradedLineNormsDualOmega := by
  intro E _ _ _ H D l Xo c Y S K _ ι _ Φ _ y M 𝔐 tie 𝔐' Fl pr j z F τ B h G ht hF hfr ⟨bB, tB, dB, bh, dh, hv⟩ bG pG
    _ ⟨v, Γ, hv1, hG, hΓ⟩ k
  have dB' : (omBlock B).det ≠ 0 := fun h0 => dB (by rw [bB.det_eq_blocks, h0, zero_mul])
  have dh' : (omBlock h).det ≠ 0 := fun h0 => dh (by rw [bh.det_eq_blocks, h0, zero_mul])
  have tB' : (omBlock B).BlockTriangular id := fun a b hab => tB (omEmb_strictMono _ _ hab)
  have eΓ : Γ = (omBlock G)ᵀ⁻¹ := (Matrix.inv_eq_right_inv hΓ).symm
  have pG' : (omBlock G).PosDef := pG.submatrix (omEmb_strictMono _ _).injective
  have e : revDual (omBlock (hᴴ * G * h)) = ((omBlock h)ᵀ⁻¹.submatrix id Fin.rev)ᴴ * Γ *
      (omBlock h)ᵀ⁻¹.submatrix id Fin.rev := by
    rw [(bmul ((bd_ct bh).mul bG) bh).1, (bmul (bd_ct bh) bG).1, revDual, tinv_mul, tinv_mul, ← eΓ,
      Matrix.conjTranspose_submatrix, Matrix.conjTranspose_nonsing_inv]
    rfl
  have e2 : (B (omEmb D.p D.q k.rev) (omEmb D.p D.q k.rev))⁻¹ = ((omBlock B)ᵀ⁻¹.submatrix Fin.rev Fin.rev) k k := by
    rw [← Matrix.transpose_nonsing_inv]
    exact (inv_diag tB' dB' k.rev).symm
  rw [e, e2]
  refine grNorm_of 𝔐' (frame_up ht (.inr τ) ((omBundle_dualFrame 𝔐 τ _ hfr).2 v hv1)) (gram_pull ht.1 hG)
    (eΓ ▸ pG'.transpose.inv) (flagO ht hF τ hv1) (tri_rev tB' dB') (by rw [det_rev]; exact det_inv_ne dB')
    (det_col (det_inv_ne dh')) (fun a b => ?_) k
  rw [rev_mul, ← tinv_mul, ← (bmul (bdA hF τ).1 bB).1]
  exact (val_inv (A := (omBlock (inFrame M F τ B))ᵀ) (h := (omBlock h)ᵀ) (𝔐'.all _) (fun a b => hv _ _)
    (by rwa [Matrix.det_transpose])).2 a b.rev
end HeightCancellation.G
