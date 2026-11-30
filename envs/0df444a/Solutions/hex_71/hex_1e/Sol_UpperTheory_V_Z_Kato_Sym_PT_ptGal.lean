-- Prove2me | solution 1 for UpperTheory.V.Z.Kato.Sym.PT.ptGal
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-29T17:56:53.221944+00:00
-- url     : https://prove2.me/submissions/83dbeb2e-f931-4874-8aa7-9624427d462b

import Definitions.hex_b7.hex_ee.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_ModularityArgument_KatoQuadraticCharacters_SymmetricPowerSymbols_UniformizerIntegrality_PtTopOf
import Definitions.hex_91.hex_80.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_ModularityArgument_KatoQuadraticCharacters_SymmetricPowerSymbols_UniformizerIntegrality_FixInv
import Definitions.hex_f4.hex_81.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_ModularityArgument_KatoQuadraticCharacters_SymmetricPowerSymbols_UniformizerIntegrality_ChB
import Definitions.hex_3d.hex_d6.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_ModularityArgument_KatoQuadraticCharacters_SymmetricPowerSymbols_UniformizerIntegrality_EdgeGeo
import Definitions.hex_ae.hex_18.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_ModularityArgument_KatoQuadraticCharacters_SymmetricPowerSymbols_CycSpec
import Definitions.hex_c7.hex_7c.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_ModularityArgument_KatoQuadraticCharacters_SymmetricPowerSymbols_ExistsAlgebraicClosureLift
import Definitions.hex_21.hex_39.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_ModularityArgument_KatoQuadraticCharacters_SymmetricPowerSymbols_UniformizerIntegrality_TopPt
import Theorems.hex_01.hex_95.Thm_GlobalTheory_K4_IsTopLift_inv_mul_mem_geo
import Theorems.hex_62.hex_21.Thm_GlobalTheory_K4_TopW_edge_inv
import Theorems.hex_43.hex_cd.Thm_GlobalTheory_K4_TopW_edge_mul_conj
import Theorems.hex_64.hex_c8.Thm_GlobalTheory_K4_gal_mem_topL
import Theorems.hex_63.hex_32.Thm_GlobalTheory_K4_isPrimitiveRoot_eOm
import Theorems.hex_ef.hex_28.Thm_GlobalTheory_K4_isPrimitiveRoot_topZeta
import Theorems.hex_f1.hex_3c.Thm_GlobalTheory_K4_isTopLift_topLift
import Theorems.hex_4f.hex_5e.Thm_GlobalTheory_K4_mem_mdl_iff
import Theorems.hex_15.hex_fc.Thm_GlobalTheory_KZ_Betti_mem_potSub
import Theorems.hex_32.hex_3e.Thm_GlobalTheory_KZ_Betti_mem_trivSub
import Theorems.hex_92.hex_20.Thm_UpperTheory_V_Z_Kato_Sym_PT_chB
import Theorems.hex_38.hex_6e.Thm_UpperTheory_V_Z_Kato_Sym_PT_cjB
import Theorems.hex_cf.hex_11.Thm_UpperTheory_V_Z_Kato_Sym_PT_edgeGeo
import Theorems.hex_9c.hex_95.Thm_UpperTheory_V_Z_Kato_Sym_admB
import Theorems.hex_53.hex_fd.Thm_UpperTheory_V_Z_Kato_Sym_lgB
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GlobalTheory.KZ.Betti.mem_potSub
attribute [local simp] GlobalTheory.KZ.Betti.mem_trivSub



set_option autoImplicit false
open scoped MatrixGroups Matrix
open GlobalTheory.KZ GlobalTheory.K4 UpperTheory.V.Z.Kato.Sym UpperTheory.V.Z.Kato.Sym.PT
attribute [local instance] algMdl
namespace UpperTheory.V.Z.Kato.Sym.PT
theorem _root_.solution :
    UpperTheory.V.Z.Kato.Sym.PT.PtGal := by
  intro Ω _ _ _ ε X l n M hl hM hd u v hu hv huF hvF e he η hη s hs w hw f hf
  haveI : IsAlgClosed Ω := IsAlgClosure.isAlgClosed ℚ
  have hm : 0 < l ^ n := pow_pos hl.pos n
  haveI : NeZero (l ^ n) := ⟨hm.ne'⟩
  obtain ⟨-, -, -, -, -, -, hlift, -⟩ := admB Ω ε X
  obtain ⟨σ, hσ⟩ := hlift (X.gal s)
  obtain ⟨c1, c2, c3, c4, c5⟩ := cjB Ω ε X M e he
  obtain ⟨-, -, -, -, -, -, hcyc⟩ := lgB Ω ε X (l ^ n) hm
  have hfix : FixF X M σ := fun g hg => by
    rw [hσ g, ((mem_mdl_iff X _ _ _).1 hg).2 s hs]
  have hc : cyc (l ^ n) s = 1 := by
    have hζ := isPrimitiveRoot_eOm ε hm.ne'
    have h1 := (hcyc s s).2.2 _ hζ.pow_eq_one
    rw [(mem_fixMu_iff s).1 hs _ ((hζ.pow_eq_one_iff_dvd M).2 hd)] at h1
    have h2 := hζ.pow_inj (ZMod.val_lt (cyc (l ^ n) s)) (ZMod.val_lt (1 : ZMod (l ^ n))) (by
      rw [← h1, ZMod.val_one_eq_one_mod, ← pow_eq_pow_mod 1 hζ.pow_eq_one, pow_one])
    exact ZMod.val_injective _ h2
  have hL : IsTopLift X M s (cj X M e σ) := fun g =>
    ⟨⟨X.gal s g, gal_mem_topL X hM.ne' hs g.2⟩, rfl, e.injective (by rw [c1 σ hfix, he, he, hσ])⟩
  have h0 := isTopLift_topLift X hM.ne' hs
  have hg := IsTopLift.inv_mul_mem_geo h0 hL
  obtain ⟨hw0, θ, hθ, hk⟩ := hw
  have hθ0 : θ ≠ 0 := by
    rintro rfl
    rw [zero_pow hm.ne'] at hθ
    exact hw0 ((algebraMap (topL X M) (topBar X M)).injective (by rw [← hθ, map_zero]))
  refine ⟨σ, hσ, e θ, by rw [← map_pow, hθ, he, hf], fun h hh => ?_⟩
  obtain ⟨hhF, hgeo⟩ := c3 h fun g _ => hh g
  have k1 : ka X (l ^ n) (e θ) h = GlobalTheory.NeedB.kum (K := topF X M) (N := l ^ n) (topZeta X M l n) θ (cj X M e h) := by
    unfold ka
    rw [← c1 h hhF]
    exact c5 l n hl.ne_zero h hhF _ _ hθ0 _
      (TopW.apply_eq_kum (isPrimitiveRoot_topZeta X M hl.ne_zero n) hw0 hθ hgeo)
  have hconj : (topLift X M s)⁻¹ * cj X M e h * (topLift X M s)⁻¹⁻¹ ∈ geo (topF X M) (topL X M) (topBar X M) := by
    rw [TopW.mem_geo] at hgeo ⊢
    intro z
    obtain ⟨z', -, hz⟩ := h0 z
    rw [inv_inv, AlgEquiv.mul_apply, AlgEquiv.mul_apply, hz, hgeo, ← hz, ← AlgEquiv.mul_apply, inv_mul_cancel,
      AlgEquiv.one_apply]
  have k2 : GlobalTheory.KEdge.edge (topChar X M l n u) (topChar X M l n v) η (cj X M e σ)⁻¹ (cj X M e h) =
      GlobalTheory.KEdge.edge (topChar X M l n u) (topChar X M l n v) η (topLift X M s)⁻¹ (cj X M e h) := by
    have e1 : (cj X M e σ)⁻¹ = ((topLift X M s)⁻¹ * cj X M e σ)⁻¹ * (topLift X M s)⁻¹ := by group
    rw [e1, TopW.edge_mul_conj, (edgeGeo _ _ _ _ _ η hη.1).1 _ (inv_mem hg) _ hconj, zero_add]
  have hi := (c2 σ σ hfix hfix).2
  have e2 : cj X M e (σ⁻¹ * h * σ) = (cj X M e σ)⁻¹ * cj X M e h * cj X M e σ := by
    rw [(c2 _ σ (c2 _ h hi.1 hhF).1 hfix).2.2.1, (c2 _ h hi.1 hhF).2.2.1, hi.2.2]
  have a := (chB Ω ε X l n M hl hM hd u hu.1 huF e he).2
  have b := (chB Ω ε X l n M hl hM hd v hv.1 hvF e he).2
  rw [k1, hk _ hgeo, ← k2, TopW.edge_inv, hc, ← e2, ← a h hhF, ← a σ hfix, ← b h hhF, ← b σ hfix]
  simp only [dif, Pt.mv, topPt, one_pow, one_mul]
  rfl
end UpperTheory.V.Z.Kato.Sym.PT
