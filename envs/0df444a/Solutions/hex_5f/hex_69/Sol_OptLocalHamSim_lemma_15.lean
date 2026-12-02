-- Prove2me | solution 1 for OptLocalHamSim.lemma_15
-- status  : ACCEPTED   (prove)
-- author  : @dbenbenn
-- created : 2026-12-02T00:12:14.575442+00:00
-- url     : https://prove2.me/submissions/eaba00f2-fbfb-4841-bfa9-99e8d86087ba

import Mathlib
import Definitions.hex_6f.hex_0b.Def_OptLocalHamSim_oaaCircuit
section
open scoped Matrix

namespace OptLocalHamSim.Dev.L15

variable {W S Dd : Type} [Fintype W] [DecidableEq W] [Fintype S] [DecidableEq S]
  [Fintype Dd] [DecidableEq Dd]

/-- abstract algebra core. -/
theorem core {X : Type} [Fintype X] [DecidableEq X]
    (V Rp : Matrix X X ℂ) (J0 : Matrix X Dd ℂ) (a : Matrix Dd Dd ℂ)
    (hV1 : Vᴴ * V = 1) (hV2 : V * Vᴴ = 1) (hJ : J0ᴴ * J0 = 1)
    (hR : Rp = (2 : ℂ) • (J0 * J0ᴴ) - 1) (ha : J0ᴴ * V * J0 = a) :
    -(V * Rp * Vᴴ * Rp * V) * J0 = J0 * ((2 : ℂ) • a) + V * J0 * (1 - (4 : ℂ) • (aᴴ * a)) := by
  have tJ : ∀ {k : Type} (Z : Matrix Dd k ℂ), J0ᴴ * (J0 * Z) = Z := by
    intro k Z; rw [← Matrix.mul_assoc, hJ, Matrix.one_mul]
  have tV1 : ∀ {k : Type} (Z : Matrix X k ℂ), Vᴴ * (V * Z) = Z := by
    intro k Z; rw [← Matrix.mul_assoc, hV1, Matrix.one_mul]
  have tV2 : ∀ {k : Type} (Z : Matrix X k ℂ), V * (Vᴴ * Z) = Z := by
    intro k Z; rw [← Matrix.mul_assoc, hV2, Matrix.one_mul]
  have ha' : J0ᴴ * (V * J0) = a := by rw [← Matrix.mul_assoc]; exact ha
  have haH : J0ᴴ * (Vᴴ * J0) = aᴴ := by
    rw [← ha', Matrix.conjTranspose_mul, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose,
      Matrix.mul_assoc]
  have hRZ : ∀ {k : Type} (Z : Matrix X k ℂ), Rp * Z = (2 : ℂ) • (J0 * (J0ᴴ * Z)) - Z := by
    intro k Z
    rw [hR, Matrix.sub_mul, Matrix.smul_mul, Matrix.one_mul, Matrix.mul_assoc]
  have h1 : Rp * J0 = J0 := by rw [hRZ, hJ, Matrix.mul_one, two_smul]; abel
  have e1 : Rp * (V * J0) = (2 : ℂ) • (J0 * a) - V * J0 := by rw [hRZ, ha']
  have e2 : Rp * (Vᴴ * J0) = (2 : ℂ) • (J0 * aᴴ) - Vᴴ * J0 := by rw [hRZ, haH]
  have e3 : Vᴴ * ((2 : ℂ) • (J0 * a) - V * J0) = (2 : ℂ) • ((Vᴴ * J0) * a) - J0 := by
    rw [Matrix.mul_sub, Matrix.mul_smul, tV1, ← Matrix.mul_assoc]
  have e4 : Rp * ((2 : ℂ) • ((Vᴴ * J0) * a) - J0) =
      (4 : ℂ) • (J0 * (aᴴ * a)) - (2 : ℂ) • ((Vᴴ * J0) * a) - J0 := by
    rw [Matrix.mul_sub, Matrix.mul_smul, ← Matrix.mul_assoc, e2, h1, Matrix.sub_mul, Matrix.smul_mul,
      Matrix.mul_assoc J0, smul_sub, smul_smul]
    rw [show (2 : ℂ) * 2 = 4 by norm_num]
  have e5 : V * ((4 : ℂ) • (J0 * (aᴴ * a)) - (2 : ℂ) • ((Vᴴ * J0) * a) - J0) =
      (4 : ℂ) • (V * J0 * (aᴴ * a)) - (2 : ℂ) • (J0 * a) - V * J0 := by
    rw [Matrix.mul_sub, Matrix.mul_sub, Matrix.mul_smul, Matrix.mul_smul, ← Matrix.mul_assoc V J0,
      ← Matrix.mul_assoc V (Vᴴ * J0) , ← Matrix.mul_assoc V Vᴴ, hV2, Matrix.one_mul]
  have key : V * (Rp * (Vᴴ * (Rp * (V * J0)))) =
      (4 : ℂ) • (V * J0 * (aᴴ * a)) - (2 : ℂ) • (J0 * a) - V * J0 := by
    rw [e1, e3, e4, e5]
  have lhs : -(V * Rp * Vᴴ * Rp * V) * J0 = -(V * (Rp * (Vᴴ * (Rp * (V * J0))))) := by
    simp only [Matrix.neg_mul, Matrix.mul_assoc]
  rw [lhs, key]
  simp only [Matrix.mul_sub, Matrix.mul_one, Matrix.mul_smul]
  abel

def J0 (s0 : S) : Matrix (S × Dd) Dd ℂ := Matrix.of fun x d => if x = (s0, d) then 1 else 0

theorem iotaZero_eq (w0 : W) (s0 : S) :
    iotaZero (Dd := Dd) w0 s0 =
      (iotaSig (Dd := Dd) w0 * J0 (Dd := Dd) s0 : Matrix (W × (S × Dd)) Dd ℂ) := by
  refine Matrix.ext fun x d => ?_
  simp only [iotaZero, iotaSig, J0, Matrix.of_apply]
  erw [Matrix.mul_apply]; rw [Finset.sum_eq_single x.2]
  · by_cases h1 : x.1 = w0 <;> by_cases h2 : x.2 = (s0, d) <;> simp [h1, h2, Prod.ext_iff] <;> tauto
  · intro b _ hb; simp [hb.symm]
  · simp

theorem iotaSig_isom (w0 : W) : (iotaSig (S := S) (Dd := Dd) w0)ᴴ * iotaSig (S := S) (Dd := Dd) w0 = 1 := by
  refine Matrix.ext fun x y => ?_
  simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, iotaSig, Matrix.of_apply, Matrix.one_apply]
  rw [Finset.sum_eq_single (w0, x)]
  · by_cases h : x = y <;> simp [h]
  · intro b _ hb
    by_cases h1 : b.1 = w0
    · have : b.2 ≠ x := fun h => hb (Prod.ext h1 h)
      simp [h1, this]
    · simp [h1]
  · simp

theorem J0_isom (s0 : S) : (J0 (Dd := Dd) s0)ᴴ * J0 (Dd := Dd) s0 = 1 := by
  refine Matrix.ext fun x y => ?_
  simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, J0, Matrix.of_apply, Matrix.one_apply]
  rw [Finset.sum_eq_single (s0, x)]
  · by_cases h : x = y <;> simp [h]
  · intro b _ hb; have : ¬ b = (s0, x) := hb
    simp [this]
  · simp

theorem JJ_apply (s0 : S) (z y : S × Dd) :
    (J0 (Dd := Dd) s0 * (J0 (Dd := Dd) s0)ᴴ) z y = if z.1 = s0 ∧ z = y then 1 else 0 := by
  erw [Matrix.mul_apply]
  simp only [J0, Matrix.conjTranspose_apply, Matrix.of_apply]
  rw [Finset.sum_eq_single z.2]
  · obtain ⟨a, b⟩ := z
    obtain ⟨c, d⟩ := y
    by_cases h1 : a = s0 <;> by_cases h2 : c = s0 <;> by_cases h3 : b = d <;>
      simp [h1, h2, h3, Prod.ext_iff] <;> grind
  · intro b _ hb
    obtain ⟨a, b'⟩ := z
    obtain ⟨c, d⟩ := y
    have hb' : b ≠ b' := hb
    by_cases h1 : a = s0 <;> by_cases h2 : c = s0 <;>
      simp [h1, h2, Prod.ext_iff, hb'.symm, hb']
  · simp

theorem Rsig_iotaSig (w0 : W) (s0 : S) :
    (Rsig (Dd := Dd) s0 * iotaSig (S := S) (Dd := Dd) w0 : Matrix (W × (S × Dd)) (S × Dd) ℂ) =
      (iotaSig (S := S) (Dd := Dd) w0 *
        ((2 : ℂ) • (J0 (Dd := Dd) s0 * (J0 (Dd := Dd) s0)ᴴ) - 1 : Matrix (S × Dd) (S × Dd) ℂ) :
          Matrix (W × (S × Dd)) (S × Dd) ℂ) := by
  refine Matrix.ext fun x y => ?_
  erw [Matrix.mul_apply, Matrix.mul_apply]
  rw [Finset.sum_eq_single x, Finset.sum_eq_single x.2]
  · simp only [Rsig, iotaSig, Matrix.of_apply, Matrix.sub_apply, Matrix.smul_apply, Matrix.one_apply, JJ_apply]
    by_cases h0 : x.1 = w0 <;> by_cases h1 : x.2.1 = s0 <;> by_cases h2 : x.2 = y <;>
      simp [h0, h1, h2] <;> split_ifs <;> norm_num
  · intro b _ hb; simp [iotaSig, hb.symm]
  · simp
  · intro b _ hb; simp [Rsig, hb.symm]
  · simp

theorem exists_V (w0 : W) (B : Matrix (W × (S × Dd)) (W × (S × Dd)) ℂ)
    (hK : PreservesK (S := S) (Dd := Dd) w0 B) :
    ∃ V : Matrix (S × Dd) (S × Dd) ℂ,
      (B * iotaSig (S := S) (Dd := Dd) w0 : Matrix (W × (S × Dd)) (S × Dd) ℂ) =
        (iotaSig (S := S) (Dd := Dd) w0 * V : Matrix (W × (S × Dd)) (S × Dd) ℂ) := by
  have h : ∀ j : S × Dd, ∃ u : S × Dd → ℂ,
      B *ᵥ (iotaSig (S := S) (Dd := Dd) w0 *ᵥ Pi.single j 1) = iotaSig w0 *ᵥ u := by
    intro j
    obtain ⟨u, hu⟩ := hK (Pi.single j 1)
    exact ⟨u, by rw [← hu]; rfl⟩
  choose u hu using h
  refine ⟨Matrix.of fun k j => u j k, ?_⟩
  refine Matrix.ext fun x j => ?_
  have h1 : (B * iotaSig (S := S) (Dd := Dd) w0) x j =
      (B *ᵥ (iotaSig (S := S) (Dd := Dd) w0 *ᵥ Pi.single j 1)) x := by
    rw [Matrix.mulVec_mulVec, Matrix.mulVec_single_one]; rfl
  have h2 : (iotaSig (S := S) (Dd := Dd) w0 * (Matrix.of fun k j => u j k)) x j =
      (iotaSig (S := S) (Dd := Dd) w0 *ᵥ u j) x := by
    simp [Matrix.mul_apply, Matrix.mulVec, dotProduct]
  rw [h1, hu j]; exact h2.symm

theorem full_output (w0 : W) (s0 : S)
    (B : Matrix (W × (S × Dd)) (W × (S × Dd)) ℂ) (hB : B ∈ Matrix.unitaryGroup (W × (S × Dd)) ℂ)
    (hK : PreservesK (S := S) (Dd := Dd) w0 B) (Ahat : Matrix Dd Dd ℂ)
    (hA : (iotaZero (Dd := Dd) w0 s0)ᴴ * B * iotaZero (Dd := Dd) w0 s0 = (1 / 2 : ℂ) • Ahat) :
    oaaCircuit s0 B * iotaZero (Dd := Dd) w0 s0 =
        iotaZero (Dd := Dd) w0 s0 * Ahat + B * iotaZero (Dd := Dd) w0 s0 * (1 - Ahatᴴ * Ahat) := by
  obtain ⟨V, hV⟩ := exists_V w0 B hK
  have hι := iotaSig_isom (S := S) (Dd := Dd) w0
  have hBu : Bᴴ * B = 1 := Matrix.mem_unitaryGroup_iff'.1 hB
  have hRι := Rsig_iotaSig (S := S) (Dd := Dd) (W := W) w0 s0
  set ι : Matrix (W × (S × Dd)) (S × Dd) ℂ := iotaSig (S := S) (Dd := Dd) w0 with hιdef
  have hV1 : Vᴴ * V = (1 : Matrix (S × Dd) (S × Dd) ℂ) := by
    have h0 : ((B * ι : Matrix (W × (S × Dd)) (S × Dd) ℂ))ᴴ * (B * ι : Matrix (W × (S × Dd)) (S × Dd) ℂ)
        = (1 : Matrix (S × Dd) (S × Dd) ℂ) := by
      rw [Matrix.conjTranspose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc Bᴴ, hBu, Matrix.one_mul, hι]
    rw [hV, Matrix.conjTranspose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc _ ι,
      hι, Matrix.one_mul] at h0
    exact h0
  have hV2 : V * Vᴴ = (1 : Matrix (S × Dd) (S × Dd) ℂ) := mul_eq_one_comm.1 hV1
  have hVdef : V = (ιᴴ * (B * ι : Matrix (W × (S × Dd)) (S × Dd) ℂ) : Matrix (S × Dd) (S × Dd) ℂ) := by
    rw [hV, ← Matrix.mul_assoc, hι, Matrix.one_mul]
  have hBH : (Bᴴ * ι : Matrix (W × (S × Dd)) (S × Dd) ℂ) = (ι * Vᴴ : Matrix (W × (S × Dd)) (S × Dd) ℂ) := by
    have h0 : ι = ((B * ι : Matrix (W × (S × Dd)) (S × Dd) ℂ) * Vᴴ : Matrix (W × (S × Dd)) (S × Dd) ℂ) := by
      rw [hV, Matrix.mul_assoc, hV2, Matrix.mul_one]
    calc (Bᴴ * ι : Matrix (W × (S × Dd)) (S × Dd) ℂ)
        = Bᴴ * ((B * ι : Matrix (W × (S × Dd)) (S × Dd) ℂ) * Vᴴ : Matrix (W × (S × Dd)) (S × Dd) ℂ) := by
          rw [← h0]
      _ = _ := by rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, hBu, Matrix.one_mul]
  set R' : Matrix (S × Dd) (S × Dd) ℂ :=
    (2 : ℂ) • (J0 (Dd := Dd) s0 * (J0 (Dd := Dd) s0)ᴴ) - 1 with hR'
  have lR : ∀ {k : Type} (Z : Matrix (S × Dd) k ℂ),
      (Rsig (Dd := Dd) (W := W) s0 * (ι * Z : Matrix (W × (S × Dd)) k ℂ) : Matrix (W × (S × Dd)) k ℂ) =
        (ι * (R' * Z : Matrix (S × Dd) k ℂ) : Matrix (W × (S × Dd)) k ℂ) := by
    intro k Z; rw [← Matrix.mul_assoc]; erw [hRι]; rw [Matrix.mul_assoc]
  have lB : ∀ {k : Type} (Z : Matrix (S × Dd) k ℂ),
      (B * (ι * Z : Matrix (W × (S × Dd)) k ℂ) : Matrix (W × (S × Dd)) k ℂ) =
        (ι * (V * Z : Matrix (S × Dd) k ℂ) : Matrix (W × (S × Dd)) k ℂ) := by
    intro k Z; rw [← Matrix.mul_assoc, hV, Matrix.mul_assoc]
  have lBH : ∀ {k : Type} (Z : Matrix (S × Dd) k ℂ),
      (Bᴴ * (ι * Z : Matrix (W × (S × Dd)) k ℂ) : Matrix (W × (S × Dd)) k ℂ) =
        (ι * (Vᴴ * Z : Matrix (S × Dd) k ℂ) : Matrix (W × (S × Dd)) k ℂ) := by
    intro k Z; rw [← Matrix.mul_assoc, hBH, Matrix.mul_assoc]
  have hU : (oaaCircuit s0 B * ι : Matrix (W × (S × Dd)) (S × Dd) ℂ) =
      -(ι * (V * (R' * (Vᴴ * (R' * V)) : Matrix (S × Dd) (S × Dd) ℂ) : Matrix (S × Dd) (S × Dd) ℂ) :
        Matrix (W × (S × Dd)) (S × Dd) ℂ) := by
    unfold oaaCircuit
    simp only [Matrix.neg_mul, Matrix.mul_assoc]
    rw [hV, lR, lBH, lR, lB]
  have hAa : (J0 (Dd := Dd) s0)ᴴ * V * J0 (Dd := Dd) s0 = (1 / 2 : ℂ) • Ahat := by
    rw [← hA, iotaZero_eq, ← hιdef]
    have h0 : ((ι * J0 (Dd := Dd) s0 : Matrix (W × (S × Dd)) Dd ℂ))ᴴ * B *
        (ι * J0 (Dd := Dd) s0 : Matrix (W × (S × Dd)) Dd ℂ) =
        (J0 (Dd := Dd) s0)ᴴ * (ιᴴ * (B * ι : Matrix (W × (S × Dd)) (S × Dd) ℂ) : Matrix (S × Dd) (S × Dd) ℂ) *
          J0 (Dd := Dd) s0 := by
      simp only [Matrix.conjTranspose_mul, Matrix.mul_assoc]
    erw [h0]
    rw [hV, ← Matrix.mul_assoc ιᴴ, hι, Matrix.one_mul, Matrix.mul_assoc]
  have hc := core (Dd := Dd) V R' (J0 (Dd := Dd) s0) ((1 / 2 : ℂ) • Ahat) hV1 hV2 (J0_isom s0) hR' hAa
  have h2a : (2 : ℂ) • ((1 / 2 : ℂ) • Ahat) = Ahat := by
    rw [smul_smul]; norm_num
  have h4 : (4 : ℂ) • (((1 / 2 : ℂ) • Ahat)ᴴ * ((1 / 2 : ℂ) • Ahat)) = Ahatᴴ * Ahat := by
    rw [Matrix.conjTranspose_smul, Matrix.smul_mul, Matrix.mul_smul, smul_smul, smul_smul]
    have : (4 : ℂ) * (star (1 / 2 : ℂ)) * (1 / 2) = 1 := by simp; norm_num
    rw [this, one_smul]
  rw [h2a, h4] at hc
  rw [iotaZero_eq, ← hιdef]
  have hM : (oaaCircuit s0 B * (ι * J0 (Dd := Dd) s0 : Matrix (W × (S × Dd)) Dd ℂ) : Matrix (W × (S × Dd)) Dd ℂ) =
      (ι * (-(V * R' * Vᴴ * R' * V) * J0 (Dd := Dd) s0 : Matrix (S × Dd) Dd ℂ) : Matrix (W × (S × Dd)) Dd ℂ) := by
    rw [← Matrix.mul_assoc, hU]
    simp only [Matrix.neg_mul, Matrix.mul_neg, Matrix.mul_assoc]
  erw [hM]
  rw [hc]
  erw [lB]
  simp only [Matrix.mul_add, Matrix.mul_assoc, Matrix.mul_sub]
  erw [Matrix.mul_assoc ι (J0 (Dd := Dd) s0) Ahat]

theorem iotaZero_isom (w0 : W) (s0 : S) :
    (iotaZero (Dd := Dd) w0 s0)ᴴ * iotaZero (Dd := Dd) w0 s0 = (1 : Matrix Dd Dd ℂ) := by
  have hι := iotaSig_isom (S := S) (Dd := Dd) w0
  rw [iotaZero_eq]
  have h0 : ((iotaSig (Dd := Dd) w0 * J0 (Dd := Dd) s0 : Matrix (W × (S × Dd)) Dd ℂ))ᴴ *
      (iotaSig (Dd := Dd) w0 * J0 (Dd := Dd) s0 : Matrix (W × (S × Dd)) Dd ℂ) =
      (J0 (Dd := Dd) s0)ᴴ * ((iotaSig (S := S) (Dd := Dd) w0)ᴴ * iotaSig (S := S) (Dd := Dd) w0 :
        Matrix (S × Dd) (S × Dd) ℂ) * J0 (Dd := Dd) s0 := by
    erw [Matrix.conjTranspose_mul]
    simp only [Matrix.mul_assoc]
    rfl
  erw [h0, hι, Matrix.mul_one]
  exact J0_isom s0

end OptLocalHamSim.Dev.L15

open scoped Matrix.Norms.L2Operator

namespace OptLocalHamSim.Dev.L15

theorem norm_le_one_of_isom {m n : Type} [Fintype m] [DecidableEq m] [Fintype n] [DecidableEq n]
    (A : Matrix m n ℂ) (h : Aᴴ * A = 1) : ‖A‖ ≤ 1 := by
  have h1 : ‖A‖ * ‖A‖ ≤ 1 := by
    rw [← Matrix.l2_opNorm_conjTranspose_mul_self, h]
    rcases isEmpty_or_nonempty n with hn | hn
    · simp [Subsingleton.elim (1 : Matrix n n ℂ) 0]
    · exact (norm_one (α := Matrix n n ℂ)).le
  nlinarith [norm_nonneg A]


end OptLocalHamSim.Dev.L15

namespace OptLocalHamSim

theorem chk_lemma_15 {W S Dd : Type} [Fintype W] [DecidableEq W] [Fintype S] [DecidableEq S]
    [Fintype Dd] [DecidableEq Dd] (w0 : W) (s0 : S)
    (B : Matrix (W × (S × Dd)) (W × (S × Dd)) ℂ) (hB : B ∈ Matrix.unitaryGroup (W × (S × Dd)) ℂ)
    (hK : PreservesK (S := S) (Dd := Dd) w0 B) (Ahat : Matrix Dd Dd ℂ)
    (hA : (iotaZero (Dd := Dd) w0 s0)ᴴ * B * iotaZero (Dd := Dd) w0 s0 = (1 / 2 : ℂ) • Ahat) :
    oaaCircuit s0 B * iotaZero (Dd := Dd) w0 s0 =
        iotaZero (Dd := Dd) w0 s0 * Ahat + B * iotaZero (Dd := Dd) w0 s0 * (1 - Ahatᴴ * Ahat) ∧
      ∀ U : Matrix Dd Dd ℂ, U ∈ Matrix.unitaryGroup Dd ℂ → ‖Ahat - U‖ ≤ 1 →
        ‖(oaaCircuit s0 B * iotaZero (Dd := Dd) w0 s0 - iotaZero (Dd := Dd) w0 s0 * U :
            Matrix (W × (S × Dd)) Dd ℂ)‖ ≤
            3 * ‖Ahat - U‖ + ‖Ahat - U‖ ^ 2 ∧
          3 * ‖Ahat - U‖ + ‖Ahat - U‖ ^ 2 ≤ 4 * ‖Ahat - U‖ := by
  have hmain := Dev.L15.full_output w0 s0 B hB hK Ahat hA
  refine ⟨hmain, fun U hU hδ => ⟨?_, ?_⟩⟩
  · have hι0 := Dev.L15.iotaZero_isom (W := W) (S := S) (Dd := Dd) w0 s0
    have hBι : ((B * iotaZero (Dd := Dd) w0 s0 : Matrix (W × (S × Dd)) Dd ℂ))ᴴ *
        (B * iotaZero (Dd := Dd) w0 s0 : Matrix (W × (S × Dd)) Dd ℂ) = (1 : Matrix Dd Dd ℂ) := by
      have hBu : Bᴴ * B = 1 := Matrix.mem_unitaryGroup_iff'.1 hB
      erw [Matrix.conjTranspose_mul]
      simp only [Matrix.mul_assoc]
      erw [← Matrix.mul_assoc Bᴴ, hBu, Matrix.one_mul]
      exact hι0
    have n1 := Dev.L15.norm_le_one_of_isom _ hι0
    have n2 := Dev.L15.norm_le_one_of_isom _ hBι
    have hUu : Uᴴ * U = (1 : Matrix Dd Dd ℂ) := Matrix.mem_unitaryGroup_iff'.1 hU
    have nU := Dev.L15.norm_le_one_of_isom _ hUu
    have nUH : ‖Uᴴ‖ ≤ 1 := by rw [Matrix.l2_opNorm_conjTranspose]; exact nU
    set ι0 : Matrix (W × (S × Dd)) Dd ℂ := iotaZero (Dd := Dd) w0 s0 with hι0def
    have e : (oaaCircuit s0 B * ι0 - ι0 * U : Matrix (W × (S × Dd)) Dd ℂ) =
        (ι0 * (Ahat - U) + (B * ι0 : Matrix (W × (S × Dd)) Dd ℂ) * (1 - Ahatᴴ * Ahat) :
          Matrix (W × (S × Dd)) Dd ℂ) := by
      erw [hmain]
      simp only [Matrix.mul_sub, Matrix.mul_one]
      abel
    have hq : (1 - Ahatᴴ * Ahat : Matrix Dd Dd ℂ) = Uᴴ * (U - Ahat) + (U - Ahat)ᴴ * Ahat := by
      rw [Matrix.conjTranspose_sub, Matrix.mul_sub, Matrix.sub_mul, hUu]
      abel
    have nA : ‖Ahat‖ ≤ 1 + ‖Ahat - U‖ := by
      calc ‖Ahat‖ = ‖U + (Ahat - U)‖ := by rw [add_sub_cancel]
        _ ≤ ‖U‖ + ‖Ahat - U‖ := norm_add_le _ _
        _ ≤ 1 + ‖Ahat - U‖ := by linarith
    have nq : ‖(1 - Ahatᴴ * Ahat : Matrix Dd Dd ℂ)‖ ≤ 2 * ‖Ahat - U‖ + ‖Ahat - U‖ ^ 2 := by
      rw [hq]
      have c1 : ‖Uᴴ * (U - Ahat)‖ ≤ ‖Ahat - U‖ := by
        refine (Matrix.l2_opNorm_mul _ _).trans ?_
        rw [norm_sub_rev U Ahat]
        exact mul_le_of_le_one_left (norm_nonneg _) nUH
      have c2 : ‖(U - Ahat)ᴴ * Ahat‖ ≤ ‖Ahat - U‖ * (1 + ‖Ahat - U‖) := by
        refine (Matrix.l2_opNorm_mul _ _).trans ?_
        rw [Matrix.l2_opNorm_conjTranspose, norm_sub_rev U Ahat]
        exact mul_le_mul_of_nonneg_left nA (norm_nonneg _)
      calc _ ≤ ‖Uᴴ * (U - Ahat)‖ + ‖(U - Ahat)ᴴ * Ahat‖ := norm_add_le _ _
        _ ≤ _ := by nlinarith
    have a1 : ‖ι0 * (Ahat - U)‖ ≤ ‖Ahat - U‖ :=
      (Matrix.l2_opNorm_mul _ _).trans (mul_le_of_le_one_left (norm_nonneg _) n1)
    have a2 : ‖(B * ι0 : Matrix (W × (S × Dd)) Dd ℂ) * (1 - Ahatᴴ * Ahat)‖ ≤
        ‖(1 - Ahatᴴ * Ahat : Matrix Dd Dd ℂ)‖ :=
      (Matrix.l2_opNorm_mul _ _).trans (mul_le_of_le_one_left (norm_nonneg _) n2)
    rw [e]
    calc _ ≤ ‖ι0 * (Ahat - U)‖ + ‖(B * ι0 : Matrix (W × (S × Dd)) Dd ℂ) * (1 - Ahatᴴ * Ahat)‖ :=
          norm_add_le _ _
      _ ≤ _ := by nlinarith
  · have h0 := norm_nonneg (Ahat - U)
    nlinarith

end OptLocalHamSim
end

theorem solution : type_of% @OptLocalHamSim.chk_lemma_15 := @OptLocalHamSim.chk_lemma_15
