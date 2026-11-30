-- Prove2me | solution 1 for UpperTheory.V.Z.Kato.Sym.PT.chB
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-29T17:09:10.477158+00:00
-- url     : https://prove2.me/submissions/a31b5a70-98fe-4134-9917-f3845d54ff20

import Definitions.hex_b7.hex_ee.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_ModularityArgument_KatoQuadraticCharacters_SymmetricPowerSymbols_UniformizerIntegrality_PtTopOf
import Definitions.hex_91.hex_80.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_ModularityArgument_KatoQuadraticCharacters_SymmetricPowerSymbols_UniformizerIntegrality_FixInv
import Definitions.hex_f4.hex_81.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_ModularityArgument_KatoQuadraticCharacters_SymmetricPowerSymbols_UniformizerIntegrality_ChB
import Theorems.hex_ef.hex_28.Thm_GlobalTheory_K4_isPrimitiveRoot_topZeta
import Theorems.hex_02.hex_79.Thm_GlobalTheory_K4_topChar_apply
import Theorems.hex_30.hex_90.Thm_GlobalTheory_K4_topRoot_pow
import Theorems.hex_38.hex_6e.Thm_UpperTheory_V_Z_Kato_Sym_PT_cjB


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped MatrixGroups Matrix
open GlobalTheory.KZ GlobalTheory.K4 UpperTheory.V.Z.Kato.Sym UpperTheory.V.Z.Kato.Sym.PT
attribute [local instance] algMdl
namespace UpperTheory.V.Z.Kato.Sym.PT
theorem _root_.solution : UpperTheory.V.Z.Kato.Sym.PT.ChB := by
  intro Ω _ _ _ ε X l n M hl hM hdvd u hu0 huF e he
  have hAC : IsAlgClosed Ω := IsAlgClosure.isAlgClosed ℚ
  have hN : l ^ n ≠ 0 := pow_ne_zero _ hl.ne_zero
  haveI : NeZero (l ^ n) := ⟨hN⟩
  have huL : u ∈ topL X M := mdl_le_lev X _ _ huF
  have hpow := topRoot_pow X M hN huL
  have h1 : e (topRoot X M (l ^ n) u) ^ l ^ n = io X u := by
    rw [← map_pow, hpow]
    exact he ⟨u, huL⟩
  refine ⟨h1, ?_⟩
  intro σ hσ
  obtain ⟨hc1, -, -, -, hlg⟩ := cjB Ω ε X M e he
  have hθ0 : topRoot X M (l ^ n) u ≠ 0 := by
    intro h
    rw [h, zero_pow hN] at hpow
    apply hu0
    have h2 : (⟨u, huL⟩ : topL X M) = 0 :=
      (algebraMap (topL X M) (topBar X M)).injective (hpow.symm.trans (map_zero _).symm)
    exact congrArg Subtype.val h2
  have hfix : cj X M e σ (topRoot X M (l ^ n) u ^ l ^ n) = topRoot X M (l ^ n) u ^ l ^ n := by
    rw [hpow]
    have h3 : (algebraMap (topL X M) (topBar X M)) ⟨u, huL⟩
        = algebraMap (topF X M) (topBar X M) ⟨u, huF⟩ := by
      rw [IsScalarTower.algebraMap_apply (topF X M) (topL X M) (topBar X M)]
      rfl
    rw [h3]
    exact (cj X M e σ).commutes _
  have hζ := isPrimitiveRoot_topZeta X M hl.ne_zero n
  have hr : (cj X M e σ (topRoot X M (l ^ n) u) * (topRoot X M (l ^ n) u)⁻¹) ^ l ^ n = 1 := by
    rw [mul_pow, inv_pow, ← map_pow, hfix]
    exact mul_inv_cancel₀ (pow_ne_zero _ hθ0)
  obtain ⟨k, hk, hkr⟩ := hζ.eq_pow_of_pow_eq_one hr
  have hex : ∃ i : ZMod (l ^ n),
      cj X M e σ (topRoot X M (l ^ n) u) = topZeta X M l n ^ i.val * topRoot X M (l ^ n) u := by
    refine ⟨(k : ZMod (l ^ n)), ?_⟩
    rw [ZMod.val_natCast_of_lt hk, hkr, inv_mul_cancel_right₀ hθ0]
  rw [topChar_apply X hl.ne_zero hdvd huF hu0 (cj X M e σ)]
  show lg X (l ^ n) (σ (e (topRoot X M (l ^ n) u))) (e (topRoot X M (l ^ n) u)) = _
  rw [← hc1 σ hσ]
  apply hlg l n hl.ne_zero σ hσ _ _ hθ0
  simp only [GlobalTheory.NeedB.kum, dif_pos hex]
  exact hex.choose_spec
end UpperTheory.V.Z.Kato.Sym.PT
