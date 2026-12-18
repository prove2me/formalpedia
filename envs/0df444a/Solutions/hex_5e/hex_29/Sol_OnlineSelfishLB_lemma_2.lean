-- Prove2me | solution 1 for OnlineSelfishLB.lemma_2
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-17T21:06:51.939828+00:00
-- url     : https://prove2.me/submissions/7689169c-3939-43b0-a6a8-ac9e4ddffce4

import Mathlib
import Definitions.hex_07.hex_25.Def_OnlineSelfishLB_Mechanism
import Theorems.hex_c1.hex_33.Thm_OnlineSelfishLB_lemma_18

open OnlineSelfishLB

/-- The fee of Lemma 18 with `Q_0 = 0`, read off from the reports `pre'` of jobs `0, …, j`. -/
noncomputable def lemma2_fee {m : ℕ} (A : OnlineAlg m) : JobFee m :=
  fun b j pre' past =>
    let pre : Fin j → ℝ := Fin.init pre'
    let p : ℝ := pre' (Fin.last j)
    0 - (∑ i, (curCompletion b pre past i *
          (A.alloc b j (Fin.snoc pre p) past i - A.alloc b j (Fin.snoc pre 0) past i) +
        1 / b i * (p * A.alloc b j (Fin.snoc pre p) past i))) +
      ∫ t in (0 : ℝ)..p, unitTime A b j pre past t

theorem solution {m : ℕ} (A : OnlineAlg m) (hA : IsValid A) :
    JobImplementable A ↔ JobMonotone A := by
  constructor
  · rintro ⟨fee, hfee⟩
    exact ((OnlineSelfishLB.lemma_18 A hA fee).mp hfee).1
  · intro hmono
    refine ⟨lemma2_fee A, (OnlineSelfishLB.lemma_18 A hA (lemma2_fee A)).mpr ⟨hmono, ?_⟩⟩
    intro b _ j pre _ past
    refine ⟨0, fun p _ => ?_⟩
    simp only [lemma2_fee, Fin.init_snoc, Fin.snoc_last]
