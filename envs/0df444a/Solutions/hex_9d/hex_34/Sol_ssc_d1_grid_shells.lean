-- Prove2me | solution 1 for ssc_d1_grid_shells
-- status  : ACCEPTED   (prove)
-- author  : @Soh Kumabe
-- created : 2026-12-05T04:55:01.055788+00:00
-- url     : https://prove2.me/submissions/9f974a58-3cf3-4f0b-9358-78d7a3845843

import Definitions.hex_44.hex_b0.Def_SscDyadic
private theorem vOdd (j k : ℕ) : padicValNat 2 (2^j*(2*k+1)) = j := by
  rw [padicValNat.mul (Nat.two_pow_pos _).ne' (by omega), padicValNat.prime_pow,
    padicValNat.eq_zero_of_not_dvd (by omega : ¬ 2 ∣ 2*k+1), Nat.add_zero]

theorem solution (a j : ℕ) (hj : j ≤ a) : (Ssc.D1.gridShell a j).card = 2^(a-j) := by
  let K := 2^(a-j)
  have modulus : 2^(a+1) = 2^j*(2*K) := by
    dsimp [K]
    rw [← Nat.pow_succ', ← pow_add]
    congr 1; omega
  let point := fun k : ℕ => ((2^j*(2*k+1):ℕ) : Ssc.D1.Grid a)
  have inside {k : ℕ} (hk : k<K) : 2^j*(2*k+1) < 2^(a+1) := by
    rw [modulus]
    exact Nat.mul_lt_mul_of_pos_left (by omega) (Nat.two_pow_pos _)
  have value {k : ℕ} (hk : k<K) : (point k).val = 2^j*(2*k+1) := ZMod.val_natCast_of_lt (inside hk)
  have eq : (Finset.range K).card = (Ssc.D1.gridShell a j).card := by
    apply Finset.card_bij (fun k _ => point k)
    · intro k hk
      have eq := value (Finset.mem_range.mp hk)
      apply Finset.mem_filter.mpr
      refine ⟨Finset.mem_erase.mpr ⟨?_,Finset.mem_univ _⟩,?_⟩
      · intro hz
        simp [hz] at eq
      · simp [Ssc.D1.gridLevel,eq]
    · intro k hk m hm h
      have h' := congrArg ZMod.val h
      rw [value (Finset.mem_range.mp hk), value (Finset.mem_range.mp hm)] at h'
      have oddEq := Nat.eq_of_mul_eq_mul_left (Nat.two_pow_pos _) h'
      omega
    · intro z hz
      obtain ⟨nonzero,hlevel⟩ := Finset.mem_filter.mp hz
      have zv := (ZMod.val_eq_zero z).not.mpr (Finset.mem_erase.mp nonzero).1
      obtain ⟨level,v,⟨k,odd⟩,dec⟩ := Nat.exists_eq_two_pow_mul_odd zv
      have decomp : z.val = 2^level*(2*k+1) := by rw [dec,odd]
      have levelEq : level=j := by
        change padicValNat 2 z.val = j at hlevel
        rwa [decomp,vOdd] at hlevel
      subst level
      have small := z.val_lt
      rw [decomp,modulus] at small
      have reduced := Nat.lt_of_mul_lt_mul_left small
      have hk : k<K := by omega
      exact ⟨k,Finset.mem_range.mpr hk,ZMod.val_injective _ ((value hk).trans decomp.symm)⟩
  simpa [K] using eq.symm
