-- Prove2me | solution 1 for WeilConjectures.PoincareDuality.KummerRows.kummerH1_equiv
-- status  : ACCEPTED   (prove)
-- author  : @Idealson
-- created : 2026-12-02T19:28:59.131886+00:00
-- url     : https://prove2.me/submissions/3088d1cd-3bdc-4f2a-b239-6d159a1e18f0

import Mathlib
import Definitions.hex_19.hex_63.Def_WeilConjectures_PoincareDuality_CurveDualityKummerH1
import Theorems.hex_fd.hex_81.Thm_WeilConjectures_PoincareDuality_KummerRows_kernelRow_exact
import Theorems.hex_25.hex_9c.Thm_WeilConjectures_PoincareDuality_KummerRows_quotientRow_exact

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-!
# Solution of `WeilConjectures.PoincareDuality.KummerRows.kummerH1_equiv`

Self-contained proof: it imports only Mathlib, the `Definitions` files and the statements of the nodes it uses; the auxiliary lemmas are inlined.
-/

set_option autoImplicit false

section

noncomputable section

open CategoryTheory CategoryTheory.Limits CategoryTheory.Abelian
open WeilConjectures.Etale WeilConjectures.CurveTrace

namespace WeilConjectures.PoincareDuality.KummerRows

section Sheaf

universe u
variable {C : Type (u + 1)} [Category.{u} C] {J : GrothendieckTopology C}
  [HasSheafify J Ab.{u + 1}] [HasExt.{u + 1} (Sheaf J Ab.{u + 1})]

private theorem H0_cokerScalar_zero_iff (D : Sheaf J Ab.{u + 1}) (n : ℕ)
    [Mono (scalar n D)] (x : D.H 0) :
    Sheaf.H.map (cokernel.π (scalar n D)) 0 x = 0 ↔ reduce (D.H 0) n x = 0 := by
  let S := ShortComplex.mk (scalar n D) (cokernel.π (scalar n D))
    (cokernel.condition (scalar n D))
  have hS : S.ShortExact := { exact := ShortComplex.exact_cokernel _, mono_f := inferInstance, epi_g := inferInstance }
  have h := map_f_range hS 0
  change (Sheaf.H.map (scalar n D) 0).range = (Sheaf.H.map (cokernel.π (scalar n D)) 0).ker at h
  change _ ↔ QuotientAddGroup.mk x = (0 : Mod (D.H 0) n)
  rw [QuotientAddGroup.eq_zero_iff, ← AddMonoidHom.mem_ker, ← h]
  constructor
  · rintro ⟨v, rfl⟩
    exact ⟨v, (H_map_nsmul_id D n 0 v).symm⟩
  · rintro ⟨v, rfl⟩
    exact ⟨v, H_map_nsmul_id D n 0 v⟩

variable (S : ShortComplex (Sheaf J Ab.{u + 1})) (n : ℕ) [Mono (scalar n S.X₃)]
  (hS : S.ShortExact)
  {M : Sheaf J Ab.{u + 1}} (a : M ⟶ S.X₁) (ha : a ≫ scalar n S.X₁ = 0)
  (hM : (ShortComplex.mk a (scalar n S.X₁) ha).ShortExact)

include hS a ha hM in
/-- H¹ through a Kummer-type sequence -/
theorem _root_.solution (hB : Subsingleton (S.X₂.H 1)) :
    Nonempty (M.H 1 ≃+ (mapMod n (Sheaf.H.map S.g 0)).ker) := by
  let R := quotientRow S n
  have hR : R.ShortExact := quotientRow_exact S n hS
  let f := Sheaf.H.map R.f 0
  let d := mapMod n (Sheaf.H.map S.g 0)
  have hmem (b : S.X₂.H 0) :
      reduce (S.X₂.H 0) n b ∈ d.ker ↔ Sheaf.H.map R.g 0 b = 0 := by
    change mapMod n (Sheaf.H.map S.g 0) (reduce (S.X₂.H 0) n b) = 0 ↔
      Sheaf.H.map (S.g ≫ cokernel.π (scalar n S.X₃)) 0 b = 0
    rw [mapMod_reduce, Sheaf.H.map_comp_apply, H0_cokerScalar_zero_iff]
  have hf (w : (W S n).H 0) : reduce (S.X₂.H 0) n (f w) ∈ d.ker := by
    apply (hmem _).mpr
    exact (AddMonoidHom.mem_ker).mp ((map_f_range hR 0) ▸ (show f w ∈ f.range from ⟨w, rfl⟩))
  let p : (W S n).H 0 →+ d.ker := ((reduce (S.X₂.H 0) n).comp f).codRestrict _ hf
  have hp : Function.Surjective p := by
    intro b
    obtain ⟨x, hx⟩ := QuotientAddGroup.mk'_surjective
      (nsmulAddMonoidHom (α := S.X₂.H 0) n).range b.val
    have hx' : x ∈ (Sheaf.H.map R.g 0).ker :=
      (AddMonoidHom.mem_ker).mpr ((hmem x).mp (hx.symm ▸ b.property))
    rw [← map_f_range hR 0] at hx'
    obtain ⟨w, hw⟩ := hx'
    exact ⟨w, Subtype.ext (by change reduce _ n (f w) = b.val; rw [hw, hx])⟩
  let u := Sheaf.H.map (toW S n) 0
  have hu (x : S.X₂.H 0) : f (u x) = n • x := by
    change Sheaf.H.map (pullback.fst S.g (scalar n S.X₃)) 0 (Sheaf.H.map (toW S n) 0 x) = _
    rw [← Sheaf.H.map_comp_apply, toW_fst, H_map_nsmul_id]
  have hker : p.ker = u.range := by
    ext w
    change p w = 0 ↔ w ∈ u.range
    constructor
    · intro hw
      have h : reduce (S.X₂.H 0) n (f w) = 0 := congrArg Subtype.val hw
      obtain ⟨x, hx⟩ := (QuotientAddGroup.eq_zero_iff _).1 h
      refine ⟨x, (H_map_f_zero_injective hR) ?_⟩
      rw [hu]
      exact hx
    · rintro ⟨x, rfl⟩
      apply Subtype.ext
      change reduce (S.X₂.H 0) n (f (u x)) = 0
      rw [hu]
      exact (QuotientAddGroup.eq_zero_iff _).mpr ⟨x, rfl⟩
  let hK := kernelRow_exact S n a ha hS hM
  exact ⟨(cokerEquiv hK 0 hB).symm.trans
    ((QuotientAddGroup.quotientAddEquivOfEq hker.symm).trans
      (QuotientAddGroup.quotientKerEquivOfSurjective p hp))⟩

end Sheaf

end WeilConjectures.PoincareDuality.KummerRows
end

end
