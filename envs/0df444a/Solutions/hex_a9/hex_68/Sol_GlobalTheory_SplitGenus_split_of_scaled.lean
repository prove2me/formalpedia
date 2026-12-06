-- Prove2me | solution 1 for GlobalTheory.SplitGenus.split_of_scaled
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-05T20:46:55.230466+00:00
-- url     : https://prove2.me/submissions/ee175a6f-273a-4bfb-a363-44a3ea06eb34

import Mathlib
import Definitions.hex_54.hex_0d.Def_Development_AbelianVarietyTheory_Definitions_ExistenceOfLattices_PermutesRefl
import Definitions.hex_da.hex_a3.Def_Formalism_LocalToGlobal_ProjectiveLattices_UnFree
import Definitions.hex_7c.hex_2c.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_ExistsSplitLatticeDatumEverySignatureStatement
import Definitions.hex_fa.hex_28.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_ExistsCoprimeScaledIsometrySameSignatureStatement
import Definitions.hex_17.hex_30.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_ExistsUnitaryConjSplitLatticeOfLocalStatement
import Definitions.hex_05.hex_e9.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_ExistsIsotropicOfIndefinite
import Definitions.hex_b8.hex_09.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_TransvectionIdentitiesUnitary
import Definitions.hex_d8.hex_e4.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_LandherrSelfDual
import Definitions.hex_ce.hex_a0.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_HermitianLatticeSignatureSplitOfIndefinite
import Theorems.hex_51.hex_7a.Thm_Formalism_MainNotions_G_EpDef_le
import Theorems.hex_c3.hex_34.Thm_Formalism_MainNotions_G_KapIDef_le
import Theorems.hex_b4.hex_77.Thm_GlobalTheory_AddLaw_Proportional_symm
import Theorems.hex_5d.hex_a0.Thm_GlobalTheory_AmpleLocal_IsLoc_le
import Theorems.hex_4d.hex_69.Thm_GlobalTheory_DominatesStalk_comap
import Theorems.hex_64.hex_dd.Thm_GlobalTheory_FlatNorm_Generates_restrict
import Theorems.hex_29.hex_ca.Thm_GlobalTheory_LocalQuad_HermClass_Congr_symm
import Theorems.hex_60.hex_54.Thm_GlobalTheory_LocalQuad_HermClass_Congr_trans
import Theorems.hex_5c.hex_2d.Thm_GlobalTheory_SepPoints_SameGerms_symm
import Theorems.hex_94.hex_0d.Thm_GlobalTheory_SqZero_IsAway_ext
import Theorems.hex_6a.hex_cf.Thm_GlobalTheory_UU_TorusCompat_trans
import Theorems.hex_6b.hex_d5.Thm_GlobalTheory_WeilMul_CommV_restrict
import Theorems.hex_d3.hex_07.Thm_ReciprocityTheory_AnForm_R_WData_trans
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans
import Theorems.hex_a1.hex_e4.Thm_ReciprocityTheory_Gal_LocalEulerCharAt_restrict
import Theorems.hex_5c.hex_0c.Thm_ReciprocityTheory_Gal_LocalEulerChar_restrict
import Theorems.hex_a4.hex_3e.Thm_ReciprocityTheory_Gal_LocalFinitenessAt_restrict
import Theorems.hex_0f.hex_e4.Thm_ReciprocityTheory_Gal_LocalFiniteness_restrict
import Theorems.hex_90.hex_48.Thm_ReciprocityTheory_Gal_LocalTateDualityAt_restrict
import Theorems.hex_e9.hex_4c.Thm_ReciprocityTheory_Gal_LocalTateDuality_restrict
import Theorems.hex_5d.hex_e8.Thm_ReciprocityTheory_Gal_UnramifiedOrthogonalityAt_restrict
import Theorems.hex_16.hex_c8.Thm_ReciprocityTheory_Gal_UnramifiedOrthogonality_restrict


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField Matrix
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory.CompRat GlobalTheory.HermModel
open scoped nonZeroDivisors
open GlobalTheory GlobalTheory.SplitGenus
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {r : ℕ}
variable {H : Host E}
namespace GlobalTheory.SplitGenus
theorem _root_.solution (D D₀ : Datum H) (hp : D₀.p = D.p) (hq : D₀.q = D.q) (Lp Lm : Submodule (𝓞 E) D₀.La)
    (ho : ∀ a ∈ Lp, ∀ b ∈ Lm, D₀.EF a b = 0) (rp : Module.finrank (𝓞 E) Lp = D₀.p)
    (rm : Module.finrank (𝓞 E) Lm = D₀.q) (sp : ∀ a ∈ Lp, a ≠ 0 → 0 < H.rt0.im * D₀.EF (H.rt • a) a)
    (sm : ∀ a ∈ Lm, a ≠ 0 → H.rt0.im * D₀.EF (H.rt • a) a < 0) (N : ℕ) (hN : 0 < N) (g : D.La →ₗ[𝓞 E] D₀.La)
    (hg : Function.Injective g) (hE : ∀ x y, D₀.EF (g x) (g y) = (N : ℤ) ^ 2 * D.EF x y)
    (hs : ∀ x, ∃ a, g a ∈ Lp ∧ g (x - a) ∈ Lm) : SplitLat D := by
  have := D.fin
  have := D₀.fin
  have htop : Lp.comap g ⊔ Lm.comap g = ⊤ := by
    refine top_le_iff.1 fun x _ => ?_
    obtain ⟨a, ha, hb⟩ := hs x
    exact Submodule.mem_sup.2 ⟨a, ha, x - a, hb, add_sub_cancel _ _⟩
  have le : ∀ L : Submodule (𝓞 E) D₀.La, Module.finrank (𝓞 E) (L.comap g) ≤ Module.finrank (𝓞 E) L := fun L =>
    LinearMap.finrank_le_finrank_of_injective (f := g.restrict (p := L.comap g) (q := L) fun _ h => h)
      fun a b h => Subtype.ext (hg (congrArg Subtype.val h))
  have h1 := Submodule.rank_add_le_rank_add_rank (Lp.comap g) (Lm.comap g)
  rw [htop, rank_top, ← Module.finrank_eq_rank, ← Module.finrank_eq_rank, ← Module.finrank_eq_rank, D.rank] at h1
  have h2 : D.p + D.q ≤ Module.finrank (𝓞 E) (Lp.comap g) + Module.finrank (𝓞 E) (Lm.comap g) := by
    exact_mod_cast h1
  have h3 := le Lp
  have h4 := le Lm
  have hN' : (0 : ℝ) < (N : ℝ) ^ 2 := by positivity
  have e : ∀ a, H.rt0.im * D₀.EF (H.rt • g a) (g a) = (N : ℝ) ^ 2 * (H.rt0.im * D.EF (H.rt • a) a) := fun a => by
    rw [← map_smul, hE]
    push_cast
    ring
  refine ⟨Lp.comap g, Lm.comap g, htop, fun a ha b hb => ?_, by omega, by omega, fun a ha h0 => ?_,
    fun a ha h0 => ?_⟩
  · have := ho _ ha _ hb
    rw [hE] at this
    exact (mul_eq_zero.1 this).resolve_left (by positivity)
  · have := sp _ ha fun h => h0 (hg (h.trans (map_zero g).symm))
    rw [e] at this
    exact (mul_pos_iff_of_pos_left hN').1 this
  · have := sm _ ha fun h => h0 (hg (h.trans (map_zero g).symm))
    rw [e] at this
    by_contra hh
    exact absurd this (not_lt.2 (mul_nonneg hN'.le (not_lt.1 hh)))
end GlobalTheory.SplitGenus
