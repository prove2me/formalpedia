-- Prove2me | solution 1 for GlobalTheory.CM.HermSq.kForm_sum_sq
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T03:28:35.900533+00:00
-- url     : https://prove2.me/submissions/7df2e206-40d6-4ad0-8730-1aeb7c781191

import Mathlib
import Definitions.hex_24.hex_f4.Def_Development_AbelianVarietyTheory_Definitions_CMLattices_IsDiffOf
import Definitions.hex_6d.hex_51.Def_Development_AbelianVarietyTheory_Proofs_CubicalLineBundles_ExistsUniqueCmHermitianLatticeForm
import Definitions.hex_9a.hex_f9.Def_Development_AbelianVarietyTheory_Proofs_CubicalLineBundles_IntegersOfCmFieldConjStructure
import Definitions.hex_5f.hex_fe.Def_Development_AbelianVarietyTheory_Proofs_CubicalLineBundles_MultipleOfHermitianFormSumOfNorms
import Theorems.hex_4b.hex_d5.Thm_GlobalTheory_CM_HermSq_exists_split
import Theorems.hex_cf.hex_4f.Thm_GlobalTheory_CM_OK_isDedekindDomain_and_projective
import Theorems.hex_b4.hex_6a.Thm_GlobalTheory_CM_exists_kForm
import Theorems.hex_b2.hex_b2.Thm_GlobalTheory_Forms_coe_levelEquiv
import Theorems.hex_89.hex_89.Thm_GlobalTheory_Serre_IsTensor_ofRetract_tmul
import Theorems.hex_f3.hex_80.Thm_GlobalTheory_coe_symplecticGroupMap
import Theorems.hex_52.hex_f0.Thm_GlobalTheory_orthogonalQuotientForm_mk
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GlobalTheory.Forms.coe_levelEquiv
attribute [local simp] GlobalTheory.Serre.IsTensor.ofRetract_tmul
attribute [local simp] GlobalTheory.coe_symplecticGroupMap
attribute [local simp] GlobalTheory.orthogonalQuotientForm_mk



set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField IsDedekindDomain
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.GeometryOfNumbersTheory
open scoped CategoryTheory.Obj
open GlobalTheory GlobalTheory.CM
open GlobalTheory GlobalTheory.CM GlobalTheory.CM.HermSq
namespace GlobalTheory.CM.HermSq
theorem _root_.solution : ∀ (E : Type) [Field E] [NumberField E] [IsCMField E] (H : Host E) (D : Datum H) (ε : ℤˣ) (h : D.La → D.La → OK H), IsKForm D ε h → (∀ x : D.La, x ≠ 0 → 0 < (ε : ℤ) * D.EF (H.w0 • x) x) → ∃ (N m : ℕ) (l : D.La →ₗ[OK H] (Fin m → OK H)) (r : (Fin m → OK H) →ₗ[OK H] D.La), 1 ≤ N ∧ r ∘ₗ l = LinearMap.id ∧ ∀ x y, (N : 𝓞 E) * (h x y : OK H) = ∑ k, ((l x k : OK H) : 𝓞 E) * H.bar (l y k : OK H) := by
  intro E _ _ _ H D ε h hh hpos
  obtain ⟨h₀, -, huniq, hherm, -, hdiag, -, n, u, w, fr⟩ := GlobalTheory.CM.exists_kForm E H D ε
  obtain ⟨-, -, ⟨br, hbr, -⟩, -⟩ := GlobalTheory.CM.OK_isDedekindDomain_and_projective E H
  obtain rfl := huniq h hh
  let g : D.La → D.La →ₗ[OK H] OK H := fun y =>
    { toFun := fun x => h₀ x y
      map_add' := fun a b => by rw [map_add]; rfl
      map_smul' := fun c a => by rw [map_smul]; rfl }
  obtain ⟨N, m, l, r, hN, hr, hl⟩ := exists_split (br := br.toRingHom) g
    (fun x y => Subtype.ext ((hherm x y).trans (hbr _).symm))
    (fun x hx => by
      have h1 := hpos x hx
      refine ⟨((ε : ℤ) * D.EF (H.w0 • x) x).toNat, by omega, Subtype.ext ?_⟩
      refine (hdiag x).trans ?_
      conv_lhs => rw [← Int.toNat_of_nonneg h1.le]
      rw [Int.cast_natCast, SubringClass.coe_natCast]) u w fr
  refine ⟨N, m, l, r, hN, hr, fun x y => ?_⟩
  have := congrArg (OK H).val (hl x y)
  simp only [map_mul, map_sum, map_natCast, Subalgebra.coe_val] at this
  simp only [← hbr]
  exact this
end GlobalTheory.CM.HermSq
