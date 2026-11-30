-- Prove2me | solution 1 for Formalism.RepresentationBoundsCohomology.N1.consequence_two_triangular
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-27T20:35:15.416894+00:00
-- url     : https://prove2.me/submissions/379229bc-76dd-4d20-9163-7251ab3dec50

import Definitions.hex_f9.hex_28.Def_Formalism_WachLatticeTwists_WachProductBases_NontrivialWachExample
import Definitions.hex_b1.hex_9c.Def_Formalism_WachLatticeTwists_WachProductBases_WachProductProofs_SaturationIntersectionHolds
import Definitions.hex_b6.hex_ed.Def_Formalism_WachLatticeTwists_WachProductBases_WachProductProofs_ConsequenceTwoTop
import Theorems.hex_76.hex_22.Thm_Formalism_RepresentationBoundsCohomology_N1_pow_smul_bij


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.RepresentationBoundsCohomology Formalism.RepresentationBoundsCohomology.N1
open Formalism.CoboundaryTransfers Finset
namespace Formalism.RepresentationBoundsCohomology.N1
theorem _root_.solution : TriangularConsequence := by
  intro L R _ _ _ P _ _ _ _ t u γR γ κ _ n a y Sx hγt hγs hmod hbij hn hS x hx
  classical
  have hbijm := pow_smul_bij t hbij
  choose wv hwv using fun (k : κ) (m : ℕ) => (hbijm m).2 (n k)
  simp only at hwv
  have hstep : ∀ k m, t • wv k (m + 1) = wv k m := by
    intro k m
    apply (hbijm m).1
    simp only
    rw [smul_smul, ← pow_succ, hwv, hwv]
  have heig : ∀ k (m : ℕ), γ (wv k m) = ((u ^ (-(a k + m)) : Lˣ) : L) • wv k m := by
    intro k m
    apply (hbijm m).1
    simp only
    have h1 : γ (t ^ m • wv k m) = ((u : L) ^ m) • (t ^ m • γ (wv k m)) := by
      rw [hγs, map_pow, hγt, smul_pow, smul_assoc]
    rw [hwv, hn] at h1
    rw [smul_comm (t ^ m), hwv]
    have h2 : t ^ m • γ (wv k m) =
        ((u ^ (-(m : ℤ)) : Lˣ) : L) • (((u : L) ^ m) • (t ^ m • γ (wv k m))) := by
      rw [smul_smul]
      have : ((u ^ (-(m : ℤ)) : Lˣ) : L) * (u : L) ^ m = 1 := by
        rw [← Units.val_pow_eq_pow_val, ← Units.val_mul, zpow_neg, zpow_natCast, inv_mul_cancel,
          Units.val_one]
      rw [this, one_smul]
    rw [h2, ← h1, smul_smul, ← Units.val_mul, ← zpow_add]
    congr 3
    ring
  have key1 : ∀ k m (b : ℤ) (r : R), ∃ r' : R,
      γ (r • wv k m) - ((u ^ (-b) : Lˣ) : L) • (r • wv k m) = r' • wv k m := by
    intro k m b r
    refine ⟨γR r * algebraMap L R ((u ^ (-(a k + m)) : Lˣ) : L) -
      algebraMap L R ((u ^ (-b) : Lˣ) : L) * r, ?_⟩
    rw [hγs, heig, ← algebraMap_smul R (((u ^ (-(a k + m)) : Lˣ) : L)) (wv k m),
      ← algebraMap_smul R (((u ^ (-b) : Lˣ) : L)) (r • wv k m)]
    module
  have key2 : ∀ k (m : ℕ) (r : R), ∃ r' : R,
      γ (r • wv k (m + 1)) - ((u ^ (-(a k + ((m + 1 : ℕ) : ℤ))) : Lˣ) : L) • (r • wv k (m + 1)) =
        r' • wv k m := by
    intro k m r
    obtain ⟨r', hr'⟩ := hmod r
    set μ : L := ((u ^ (-(a k + ((m + 1 : ℕ) : ℤ))) : Lˣ) : L) with hμ
    refine ⟨r' * algebraMap L R μ, ?_⟩
    rw [← hstep k m]
    have e2 : γR r = r + t * r' := by rw [← hr']; ring
    rw [hγs, heig, ← hμ, ← algebraMap_smul R μ (wv k (m + 1)),
      ← algebraMap_smul R μ (r • wv k (m + 1)), e2]
    module
  have pres : ∀ k m (T : Finset ℤ) (r : R), ∃ r' : R,
      Polynomial.aeval γ (∏ b ∈ T, (Polynomial.X - Polynomial.C (((u ^ (-b) : Lˣ) : L))))
        (r • wv k m) = r' • wv k m := by
    intro k m T
    induction T using Finset.induction_on with
    | empty => intro r; exact ⟨r, by simp⟩
    | insert b T hb ih =>
      intro r
      obtain ⟨r₁, h1⟩ := ih r
      obtain ⟨r₂, h2⟩ := key1 k m b r₁
      refine ⟨r₂, ?_⟩
      rw [Finset.prod_insert hb, map_mul, Module.End.mul_apply, h1, ← h2]
      simp [Module.algebraMap_end_apply]
  have main : ∀ k (m : ℕ) (T : Finset ℤ), (∀ j ∈ Finset.Icc (1 : ℤ) m, a k + j ∈ T) → ∀ r : R,
      ∃ r' : R, Polynomial.aeval γ (∏ b ∈ T, (Polynomial.X - Polynomial.C (((u ^ (-b) : Lˣ) : L))))
        (r • wv k m) = r' • wv k 0 := by
    intro k m
    induction m with
    | zero => intro T _ r; exact pres k 0 T r
    | succ m ih =>
      intro T hT r
      have hb₀ : a k + ((m + 1 : ℕ) : ℤ) ∈ T :=
        hT _ (Finset.mem_Icc.2 ⟨by push_cast; omega, le_refl _⟩)
      obtain ⟨r₁, h1⟩ := key2 k m r
      obtain ⟨r₂, h2⟩ := ih (T.erase (a k + ((m + 1 : ℕ) : ℤ))) (by
        intro j hj
        obtain ⟨hj1, hj2⟩ := Finset.mem_Icc.1 hj
        refine Finset.mem_erase.2 ⟨by push_cast; omega, hT j (Finset.mem_Icc.2 ⟨hj1, ?_⟩)⟩
        push_cast; omega) r₁
      refine ⟨r₂, ?_⟩
      rw [← Finset.prod_erase_mul T _ hb₀, map_mul, Module.End.mul_apply, ← h2, ← h1]
      simp [Module.algebraMap_end_apply]
  obtain ⟨r, hr⟩ := (Submodule.mem_span_range_iff_exists_fun R).1 hx
  have hxsum : x = ∑ k, r k • wv k y := by
    apply (hbijm y).1
    simp only
    rw [← hr, smul_sum]
    refine sum_congr rfl fun k _ => ?_
    rw [smul_comm, hwv]
  rw [hxsum, map_sum]
  refine Submodule.sum_mem _ fun k _ => ?_
  obtain ⟨r', h'⟩ := main k y Sx (hS k) (r k)
  rw [h']
  have h0 : wv k 0 = n k := by simpa using hwv k 0
  rw [h0]
  exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨k, rfl⟩)
end Formalism.RepresentationBoundsCohomology.N1
