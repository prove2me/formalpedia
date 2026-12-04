-- Prove2me | solution 1 for GlobalTheory.IsomModN.exists_isometry_mod
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-03T16:00:28.911299+00:00
-- url     : https://prove2.me/submissions/cba21bf8-c81d-450e-bf9a-8d5a8f4d68b7

import Mathlib
import Definitions.hex_04.hex_70.Def_Development_AbelianVarietyTheory_Definitions_SpanningFamilies_IsBaseClassLevelAdapted
import Definitions.hex_aa.hex_df.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_FiniteResidueFieldAdicCompletionIntegers
import Definitions.hex_d3.hex_c6.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_FiniteAdeleStrongApproximationModNat
import Definitions.hex_ad.hex_89.Def_Development_AbelianVarietyTheory_Proofs_SiegelThetaTransformation_ExistsIsometryModPrimePow
import Theorems.hex_52.hex_d1.Thm_GlobalTheory_IsomModN_vec_mem
import Theorems.hex_53.hex_5b.Thm_GlobalTheory_IsomModN_exists_approx
import Theorems.hex_52.hex_b3.Thm_GlobalTheory_IsomModN_exists_div
import Theorems.hex_32.hex_fb.Thm_GlobalTheory_IsomModN_exists_linear_approx
import Theorems.hex_15.hex_66.Thm_GlobalTheory_IsomModN_hermLoc_vec
import Theorems.hex_38.hex_7d.Thm_GlobalTheory_IsomModN_hermLoc_add_left
import Theorems.hex_7f.hex_70.Thm_GlobalTheory_IsomModN_hermLoc_add_right
import Theorems.hex_df.hex_ec.Thm_GlobalTheory_IsomModN_hermLoc_nsmul_left
import Theorems.hex_a8.hex_c9.Thm_GlobalTheory_IsomModN_hermLoc_nsmul_right
import Theorems.hex_c1.hex_7e.Thm_GlobalTheory_IsomModN_hermLoc_mulVec
import Theorems.hex_15.hex_97.Thm_GlobalTheory_IsomModN_hermLoc_mem

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.FD ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.L2.Pj GlobalTheory
open IsDedekindDomain GlobalTheory.SelfDualGenus
open scoped Matrix nonZeroDivisors
noncomputable section
open GlobalTheory GlobalTheory.IsomModN
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {r : ℕ}
namespace GlobalTheory.IsomModN
theorem _root_.solution {G G' : Matrix (Fin r) (Fin r) E} {L L' : Submodule (𝓞 E) (Fin r → E)}
    (hL : ReciprocityTheory.MultiplicativeHeights.IsLattice L) (hL' : ReciprocityTheory.MultiplicativeHeights.IsLattice L') {M : Submodule (𝓞 E) (Fin 1 → E)}
    (hM : ReciprocityTheory.MultiplicativeHeights.IsLattice M) (h : ∀ x ∈ L', ∀ y ∈ L', (fun _ => herm G' x y) ∈ M)
    (hγ : ∀ v : HeightOneSpectrum (𝓞 (maximalRealSubfield E)), ∃ γ, IsLocalIsometry v G' L' G L γ) {n : ℕ} (hn : 0 < n) :
    ∃ f : L →ₗ[𝓞 E] L', ((∀ a, (∃ e, f a = n • e) ↔ ∃ e, a = n • e) ∧ ∀ a', ∃ a e, a' = f a + n • e) ∧
      ∀ a a' : L, ∃ m ∈ M, herm G' (f a) (f a') - herm G a a' = n • m 0 := by
  choose γ hγ using hγ
  obtain ⟨f, hf⟩ := exists_linear_approx hL.1 hL'.1 hn (fun v => (γ v).1) fun v x hx => ((hγ v).2 x).1 hx
  have hinv : ∀ v (x : Fin r → LocAlg v), (γ v).1 *ᵥ (((γ v)⁻¹).1 *ᵥ x) = x := fun v x => by
    rw [Matrix.mulVec_mulVec, Units.mul_inv, Matrix.one_mulVec]
  have hinv' : ∀ v (x : Fin r → LocAlg v), ((γ v)⁻¹).1 *ᵥ ((γ v).1 *ᵥ x) = x := fun v x => by
    rw [Matrix.mulVec_mulVec, Units.inv_mul, Matrix.one_mulVec]
  have hback : ∀ v, ∀ x ∈ locLattice v L', ((γ v)⁻¹).1 *ᵥ x ∈ locLattice v L := fun v x hx =>
    ((hγ v).2 _).2 (by rwa [hinv])
  refine ⟨f, ⟨fun a => ⟨?_, ?_⟩, fun a' => ?_⟩, fun a a' => ?_⟩
  · rintro ⟨e, he⟩
    obtain ⟨y, hy, e⟩ := exists_div hL hn (x := a) fun v => by
      obtain ⟨u, hu, eu⟩ := hf a v
      refine ⟨_, hback v _ (add_mem (vec_mem v e.2) hu), ?_⟩
      rw [← Matrix.mulVec_smul, ← hinv' v (vec v a), eu, he, Submodule.coe_smul_of_tower, map_nsmul, smul_add]
    exact ⟨⟨y, hy⟩, Subtype.ext e⟩
  · rintro ⟨e, rfl⟩
    exact ⟨f e, map_nsmul _ _ _⟩
  · obtain ⟨b, hb, h1⟩ := exists_approx hL.1 hn (fun v => ((γ v)⁻¹).1 *ᵥ vec v (a' : Fin r → E))
      fun v => hback v _ (vec_mem v a'.2)
    obtain ⟨y, hy, e⟩ := exists_div hL' hn (x := a' - f ⟨b, hb⟩) fun v => by
      obtain ⟨u, hu, eu⟩ := hf ⟨b, hb⟩ v
      obtain ⟨w, hw, ew⟩ := h1 v
      refine ⟨_, add_mem hu (((hγ v).2 _).1 hw), ?_⟩
      rw [map_sub, ← hinv v (vec v a'), ew, Matrix.mulVec_add, eu, Matrix.mulVec_smul, smul_add]
      abel
    exact ⟨⟨b, hb⟩, ⟨y, hy⟩, Subtype.ext (sub_eq_iff_eq_add'.1 e)⟩
  · obtain ⟨m, hm, e⟩ := exists_div hM hn (x := fun _ => herm G' (f a) (f a') - herm G a a') fun v => by
      obtain ⟨u, hu, eu⟩ := hf a v
      obtain ⟨u', hu', eu'⟩ := hf a' v
      have hγa := ((hγ v).2 _).1 (vec_mem v a'.2)
      refine ⟨_, neg_mem (add_mem (hermLoc_mem v G' h (vec_mem v (f a).2) hu')
        (hermLoc_mem v G' h hu hγa)), funext fun i => ?_⟩
      change locEmb v (herm G' (f a) (f a') - herm G a a') = n • -(hermLoc v G' (vec v (f a)) u' +
        hermLoc v G' u ((γ v).1 *ᵥ vec v a'))
      rw [map_sub, ← hermLoc_vec, ← hermLoc_vec, ← hermLoc_mulVec v G' (hγ v).1, eu, hermLoc_add_left,
        hermLoc_nsmul_left]
      conv_lhs => rw [eu', hermLoc_add_right, hermLoc_nsmul_right, ← eu']
      rw [smul_neg, smul_add]
      abel
    exact ⟨m, hm, congrFun e 0⟩
end GlobalTheory.IsomModN
