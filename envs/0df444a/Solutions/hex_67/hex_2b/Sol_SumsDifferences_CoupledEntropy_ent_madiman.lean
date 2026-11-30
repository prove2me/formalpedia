-- Prove2me | solution 1 for SumsDifferences.CoupledEntropy.ent_madiman
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T04:22:04.329075+00:00
-- url     : https://prove2.me/submissions/bb95df97-3fab-4eb0-8b4c-7a22688b5f99

module
public import Mathlib
public import Definitions.hex_e4.hex_7c.Def_SumDifference_FinEntropy
public import Definitions.hex_c8.hex_cc.Def_SumDifference_JointEntropy
public import Definitions.hex_98.hex_1a.Def_SumDifference_CondEntropy
public import Definitions.hex_0b.hex_11.Def_SumDifference_ProductLaw
public import Definitions.hex_ae.hex_8c.Def_SumDifference_EntropySumsetCalculus
public import Theorems.hex_15.hex_5b.Thm_SumsDifferences_CoupledEntropy_pushEntropy_reindex
public import Theorems.hex_f0.hex_d3.Thm_SumsDifferences_CoupledEntropy_pushEntropy_eq_ent
public import Theorems.hex_13.hex_c0.Thm_SumsDifferences_CoupledEntropy_pushWeight_support_id
public import Theorems.hex_0c.hex_48.Thm_SumsDifferences_CoupledEntropy_ent_eq_pushEntropy_id
public import Theorems.hex_cf.hex_33.Thm_SumsDifferences_CoupledEntropy_IsLaw_nonneg_on
public import Theorems.hex_60.hex_c8.Thm_SumsDifferences_CoupledEntropy_pushWeight_add_eq_mul
public import Theorems.hex_ef.hex_48.Thm_SumsDifferences_CoupledEntropy_pushWeight_mul
public import Theorems.hex_0a.hex_7b.Thm_SumsDifferences_CoupledEntropy_ent_mul_eq_pushEntropy
public import Theorems.hex_0e.hex_cf.Thm_SumsDifferences_productLaw_nonneg
public import Theorems.hex_52.hex_6f.Thm_SumsDifferences_productLaw_sum
public import Theorems.hex_1c.hex_07.Thm_SumsDifferences_pushEntropy_eq_of_comp
public import Theorems.hex_3f.hex_2f.Thm_SumsDifferences_pushEntropy_productLaw_pair
public import Theorems.hex_97.hex_6d.Thm_SumsDifferences_pushEntropy_submodular


set_option autoImplicit true
@[expose] public section
public section
open Finset Real Pointwise
open SumsDifferences
open SumsDifferences.CoupledEntropy
variable {G : Type*} [AddCommGroup G] [DecidableEq G]
namespace SumsDifferences.CoupledEntropy
theorem _root_.solution {f g k : AddMonoidAlgebra ℝ G} (hf : IsLaw f) (hg : IsLaw g)
    (hk : IsLaw k) : ent (f * g * k) + ent g ≤ ent (f * g) + ent (g * k) := by
  classical
  set S := f.coeff.support
  set T := g.coeff.support
  set U := k.coeff.support
  set r : G × G → ℝ := productLaw (⇑g.coeff) (⇑k.coeff) with hr
  set P : G × G × G → ℝ := productLaw (⇑f.coeff) r with hP
  set Ω := S ×ˢ (T ×ˢ U) with hΩ
  have hr0 : ∀ j ∈ T ×ˢ U, 0 ≤ r j := productLaw_nonneg hg.nonneg_on hk.nonneg_on
  have hrs : ∑ j ∈ T ×ˢ U, r j = 1 := productLaw_sum hg.2 hk.2
  have hP0 : ∀ i ∈ Ω, 0 ≤ P i := productLaw_nonneg hf.nonneg_on hr0
  have hPs : ∑ i ∈ Ω, P i = 1 := productLaw_sum hf.2 hrs
  -- the random variables
  have hsub := pushEntropy_submodular hP0 hPs (fun ω : G × G × G => ω.1)
    (fun ω : G × G × G => ω.1 + (ω.2.1 + ω.2.2)) (fun ω : G × G × G => ω.2.2)
  -- `H(X, S, Z) = H(X) + H(Y) + H(Z)`
  have eXSZ : pushEntropy Ω P (fun ω : G × G × G => (ω.1, ω.1 + (ω.2.1 + ω.2.2), ω.2.2))
      = ent f + ent g + ent k := by
    have e : pushEntropy Ω P (fun ω : G × G × G => (ω.1, ω.1 + (ω.2.1 + ω.2.2), ω.2.2))
        = pushEntropy Ω P (fun ω : G × G × G => (id ω.1, id ω.2)) :=
      pushEntropy_eq_of_comp hP0 (fun c : G × G × G => (c.1, c.2.1 - c.1 - c.2.2, c.2.2))
        (fun c : G × G × G => (c.1, c.1 + (c.2.1 + c.2.2), c.2.2))
        (fun ω _ => by simp) (fun ω _ => rfl)
    rw [e, pushEntropy_productLaw_pair hf.nonneg_on hr0 hf.2 hrs, ← ent_eq_pushEntropy_id]
    have e2 : pushEntropy (T ×ˢ U) r id = pushEntropy (T ×ˢ U) r (fun ω => (id ω.1, id ω.2)) :=
      rfl
    rw [e2, pushEntropy_productLaw_pair hg.nonneg_on hk.nonneg_on hg.2 hk.2,
      ← ent_eq_pushEntropy_id, ← ent_eq_pushEntropy_id]
    ring
  -- `H(S) = H(f * g * k)`
  have eS : pushEntropy Ω P (fun ω : G × G × G => ω.1 + (ω.2.1 + ω.2.2)) = ent (f * g * k) := by
    rw [mul_assoc]
    exact pushEntropy_eq_ent (pushWeight_add_eq_mul (F₁ := id) (pushWeight_support_id f)
      (pushWeight_mul g k))
  -- `H(X, S) = H(X) + H(Y + Z)`
  have eXS : pushEntropy Ω P (fun ω : G × G × G => (ω.1, ω.1 + (ω.2.1 + ω.2.2)))
      = ent f + ent (g * k) := by
    have e : pushEntropy Ω P (fun ω : G × G × G => (ω.1, ω.1 + (ω.2.1 + ω.2.2)))
        = pushEntropy Ω P (fun ω : G × G × G => (id ω.1, ω.2.1 + ω.2.2)) :=
      pushEntropy_eq_of_comp hP0 (fun c : G × G => (c.1, c.2 - c.1))
        (fun c : G × G => (c.1, c.1 + c.2)) (fun ω _ => by simp) (fun ω _ => rfl)
    rw [e, pushEntropy_productLaw_pair hf.nonneg_on hr0 hf.2 hrs (id : G → G)
      (fun ω : G × G => ω.1 + ω.2), ← ent_eq_pushEntropy_id, ← ent_mul_eq_pushEntropy]
  -- `H(S, Z) = H(X + Y) + H(Z)`
  have eSZ : pushEntropy Ω P (fun ω : G × G × G => (ω.1 + (ω.2.1 + ω.2.2), ω.2.2))
      = ent (f * g) + ent k := by
    have e : pushEntropy Ω P (fun ω : G × G × G => (ω.1 + (ω.2.1 + ω.2.2), ω.2.2))
        = pushEntropy Ω P (fun ω : G × G × G => ((fun c : (G × G) × G => (c.1.1 + c.1.2, c.2))
          ((fun ω : G × G × G => ((ω.1, ω.2.1), ω.2.2)) ω))) :=
      pushEntropy_eq_of_comp hP0 (fun c : G × G => (c.1 - c.2, c.2))
        (fun c : G × G => (c.1 + c.2, c.2)) (fun ω _ => by simp; abel)
        (fun ω _ => Prod.ext (add_assoc _ _ _) rfl)
    rw [e]
    refine Eq.trans (pushEntropy_reindex (p' := productLaw (productLaw (⇑f.coeff) (⇑g.coeff))
      (⇑k.coeff)) (fun ω : G × G × G => ((ω.1, ω.2.1), ω.2.2))
      (fun a _ b _ hab => by
        simp only [Prod.mk.injEq] at hab
        exact Prod.ext hab.1.1 (Prod.ext hab.1.2 hab.2))
      (fun ω _ => by simp only [hP, hr, productLaw]; ring)
      (fun c : (G × G) × G => (c.1.1 + c.1.2, c.2))) ?_
    have himg : Ω.image (fun ω : G × G × G => ((ω.1, ω.2.1), ω.2.2)) = (S ×ˢ T) ×ˢ U := by
      ext ⟨⟨a, b⟩, c⟩
      simp only [hΩ, Finset.mem_image, Finset.mem_product, Prod.exists, Prod.mk.injEq]
      constructor
      · rintro ⟨a', b', c', ⟨h1, h2, h3⟩, ⟨rfl, rfl⟩, rfl⟩; exact ⟨⟨h1, h2⟩, h3⟩
      · rintro ⟨⟨h1, h2⟩, h3⟩; exact ⟨a, b, c, ⟨h1, h2, h3⟩, ⟨rfl, rfl⟩, rfl⟩
    rw [himg]
    exact (pushEntropy_productLaw_pair (productLaw_nonneg hf.nonneg_on hg.nonneg_on)
      hk.nonneg_on (productLaw_sum hf.2 hg.2) hk.2 (fun ω : G × G => ω.1 + ω.2) (id : G → G)).trans
      (congrArg₂ (· + ·) (ent_mul_eq_pushEntropy f g).symm (ent_eq_pushEntropy_id k).symm)
  rw [eXSZ, eS, eXS, eSZ] at hsub
  linarith
end SumsDifferences.CoupledEntropy
