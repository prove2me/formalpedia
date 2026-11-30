-- Prove2me | solution 1 for NetworkEquilibriumCLS.LinearNash.circuitflip_to_nodemaxcut
-- status  : ACCEPTED   (disprove)
-- author  : @Shuze Chen
-- created : 2026-11-28T04:47:20.375051+00:00
-- url     : https://prove2.me/submissions/b6012432-5f70-4063-a8e2-0bd5f75e33fa

import Definitions.hex_39.hex_50.Def_NetworkEquilibriumCLS_LinearNash_CircuitFlip
import Definitions.hex_c8.hex_10.Def_NetworkEquilibriumCLS_LinearNash_NodeMaxCut
set_option autoImplicit false

namespace NF2dis
open NetworkEquilibriumCLS.LinearNash ConstrSOSP Filter Topology

theorem step_right {Γ : Type} (M : CookPvsNP.TM Γ) (c : CookPvsNP.Cfg Γ M.Q) :
    (M.step c).right.length ≤ c.right.length + 1 := by
  unfold CookPvsNP.TM.step
  split_ifs
  · omega
  · rcases h : M.δ c.state c.head with ⟨q', s', mv⟩
    cases mv
    · simp only
      cases c.left <;> simp
    · simp; omega

theorem run_right {Γ : Type} (M : CookPvsNP.TM Γ) (n : ℕ) (c : CookPvsNP.Cfg Γ M.Q) :
    (M.run n c).right.length ≤ c.right.length + n := by
  induction n with
  | zero => simp [CookPvsNP.TM.run]
  | succ n ih =>
    unfold CookPvsNP.TM.run at *
    rw [Function.iterate_succ_apply']
    have := step_right M ((M.step)^[n] c)
    omega

theorem output_len {Γ : Type} (M : CookPvsNP.TM Γ) (c : CookPvsNP.Cfg Γ M.Q) :
    (M.output c).length ≤ c.right.length + 1 := by
  unfold CookPvsNP.TM.output
  rw [List.length_reverse]
  have := List.length_dropWhile_le (p := Option.isNone) (c.head :: c.right).reverse
  simp only [List.length_reverse, List.length_cons] at this
  omega

theorem poly_len {S₁ S₂ : Type} (f : List S₁ → List S₂) (hf : CookPvsNP.PolyTimeComputable f) :
    ∃ k : ℕ, ∀ x, (f x).length ≤ x.length + (x.length ^ k + k) + 1 := by
  obtain ⟨Γ, _, ι₁, ι₂, M, k, h⟩ := hf
  refine ⟨k, fun x => ?_⟩
  have e := congrArg List.length (h x).2
  simp only [List.length_map] at e
  rw [← e]
  refine (output_len M _).trans ?_
  have := run_right M (x.length ^ k + k) (M.init (x.map ι₁))
  have hi : (M.init (x.map ι₁)).right.length ≤ x.length := by
    simp [CookPvsNP.TM.init]
  omega

def dec : List Bool → List Bool
  | true :: b :: rest => b :: dec rest
  | _ => []

theorem dec_spec (L r : List Bool) :
    dec (L.flatMap (fun β => [true, β]) ++ (false :: false :: r)) = L := by
  induction L with
  | nil => rfl
  | cons b L ih => simp [dec, ih]

theorem dec_encBin (m : ℕ) (r : List Bool) :
    dec (QAlgorithms.LocalHamiltonian.encBin m ++ r) = m.bits := by
  unfold QAlgorithms.LocalHamiltonian.encBin
  rw [List.append_assoc]
  exact dec_spec _ _

def CK (K : ℕ) : Circuit := ⟨2 ^ K, [], []⟩

theorem CK_wf (K : ℕ) : FlipCircuitWF (CK K) := by
  refine ⟨fun k hk => ?_, fun o ho => ?_⟩
  · simp [CK] at hk
  · simp [CK] at ho

theorem encBin_len (m : ℕ) : (QAlgorithms.LocalHamiltonian.encBin m).length = 2 * m.size + 2 := by
  unfold QAlgorithms.LocalHamiltonian.encBin
  rw [List.length_append, List.length_flatMap, ← Nat.size_eq_bits_len]
  simp only [List.length_cons, List.length_nil, List.map_const', List.sum_replicate, smul_eq_mul]
  omega

theorem CK_len (K : ℕ) : (encCircuit (CK K)).length = 2 * K + 8 := by
  unfold encCircuit
  simp only [CK, List.length_append, encBin_len, Nat.size_pow, List.length_nil, List.flatMap_nil,
    Nat.size_zero]
  omega

theorem n_big (K : ℕ) (C : Circuit) (h : encCircuit (CK K) = encCircuit C) : 2 ^ K ≤ C.n := by
  have e := congrArg dec h
  unfold encCircuit at e
  simp only [List.append_assoc] at e
  rw [dec_encBin, dec_encBin] at e
  have e2 := congrArg List.length e
  rw [Nat.size_eq_bits_len, Nat.size_eq_bits_len] at e2
  simp only [CK, Nat.size_pow] at e2
  exact Nat.lt_size.1 (by omega)

theorem mono_poly (k a b : ℕ) (h : a ≤ b) : a + (a ^ k + k) + 1 ≤ b + (b ^ k + k) + 1 := by
  have := Nat.pow_le_pow_left h k
  omega

theorem poly_bound (k X : ℕ) (hX : 1 ≤ X) : X + (X ^ k + k) + 1 ≤ (k + 3) * X ^ (k + 1) := by
  have h1 : X ≤ X ^ (k + 1) := by
    calc X = X ^ 1 := (pow_one X).symm
      _ ≤ X ^ (k + 1) := Nat.pow_le_pow_right hX (by omega)
  have h2 : X ^ k ≤ X ^ (k + 1) := Nat.pow_le_pow_right hX (by omega)
  have h3 : 1 ≤ X ^ (k + 1) := Nat.one_le_pow _ _ hX
  nlinarith

theorem exp_beats (A E : ℕ) : ∃ K : ℕ, A * (2 * K + 8) ^ E < 2 ^ K := by
  have h := tendsto_pow_const_div_const_pow_of_one_lt E (r := (2 : ℝ)) one_lt_two
  have hε : (0 : ℝ) < 1 / ((A : ℝ) * 3 ^ E + 1) := by positivity
  obtain ⟨N, hN⟩ := eventually_atTop.1 ((tendsto_order.1 h).2 _ hε)
  refine ⟨max N 8, ?_⟩
  set K := max N 8 with hK
  have hK8 : 8 ≤ K := le_max_right _ _
  have hlt := hN K (le_max_left _ _)
  have h2 : (0 : ℝ) < 2 ^ K := by positivity
  rw [div_lt_div_iff₀ h2 (by positivity)] at hlt
  have hle : (2 * K + 8) ^ E ≤ 3 ^ E * K ^ E := by
    rw [← mul_pow]; exact Nat.pow_le_pow_left (by omega) E
  have hr : ((A * (3 ^ E * K ^ E) : ℕ) : ℝ) < (2 ^ K : ℕ) := by
    push_cast
    have hk0 : (0 : ℝ) ≤ (K : ℝ) ^ E := by positivity
    nlinarith
  have := Nat.cast_lt.1 hr
  calc A * (2 * K + 8) ^ E ≤ A * (3 ^ E * K ^ E) := Nat.mul_le_mul_left _ hle
    _ < 2 ^ K := this


theorem no_reduce (T : TetrisHard.Rows.SearchProblem)
    (hT : ∀ x, T.valid x → ∃ t, T.answer x t ∧ t.length ≤ x.length) :
    ¬ CardinalMatching.SearchReduces circuitFlipSearch T := by
  rintro ⟨f, g, hf, hg, H⟩
  obtain ⟨a, ha⟩ := poly_len f hf
  obtain ⟨b, hb⟩ := poly_len g hg
  obtain ⟨K, hK⟩ := exp_beats ((b + 3) * (a + 5) ^ (b + 1)) ((a + 1) * (b + 1))
  set s := encCircuit (CK K) with hs
  have hv : circuitFlipSearch.valid s := ⟨CK K, CK_wf K, rfl⟩
  obtain ⟨hR, hA⟩ := H s hv
  obtain ⟨t, htA, htf⟩ := hT (f s) hR
  have ans := hA t htA
  obtain ⟨C, _, hsC, hlen, _⟩ := ans
  have hbig := n_big K C hsC
  set z := s.map (some ∘ Sum.inl) ++ none :: t.map (some ∘ Sum.inr) with hz
  have hsl : s.length = 2 * K + 8 := CK_len K
  have hfl := ha s
  have hzl : z.length = s.length + 1 + t.length := by simp [hz]; omega
  have hgl := hb z
  rw [← hlen] at hbig
  set S := 2 * K + 8 with hS8
  have hS1 : 1 ≤ S := by omega
  have hF : (f s).length ≤ (a + 3) * S ^ (a + 1) := by
    rw [hsl] at hfl; exact hfl.trans (poly_bound a S hS1)
  have hZ : z.length ≤ (a + 5) * S ^ (a + 1) := by
    have : S ≤ S ^ (a + 1) := by
      calc S = S ^ 1 := (pow_one S).symm
        _ ≤ S ^ (a + 1) := Nat.pow_le_pow_right hS1 (by omega)
    rw [hzl, hsl]; nlinarith
  have hZ1 : 1 ≤ (a + 5) * S ^ (a + 1) := by
    have := Nat.one_le_pow (a + 1) S hS1; nlinarith
  have hG : (g z).length ≤ (b + 3) * ((a + 5) * S ^ (a + 1)) ^ (b + 1) :=
    hgl.trans ((mono_poly b _ _ hZ).trans (poly_bound b _ hZ1))
  have e : (b + 3) * ((a + 5) * S ^ (a + 1)) ^ (b + 1) = (b + 3) * (a + 5) ^ (b + 1) * S ^ ((a + 1) * (b + 1)) := by
    rw [mul_pow, ← pow_mul]; ring
  rw [e] at hG
  omega

theorem rows_len {n : ℕ} (r : Fin n → List Bool) (hr : ∀ i, r i ≠ []) :
    n ≤ ((List.ofFn r).flatMap id).length := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [List.ofFn_succ, List.flatMap_cons, List.length_append]
    have h1 := ih (fun i => r i.succ) (fun i => hr _)
    have h2 := List.length_pos_of_ne_nil (hr 0)
    simp only [id] at h1 ⊢
    omega

theorem encList_len_ge {α : Type} (e : α → List Bool) (he : ∀ a, e a ≠ []) {n : ℕ} (v : Fin n → α) :
    n ≤ (encList e (List.ofFn v)).length := by
  unfold encList
  have := rows_len (fun i => e (v i)) (fun i => he _)
  have h : (List.ofFn v).flatMap e = (List.ofFn fun i => e (v i)).flatMap id := by
    rw [List.flatMap_id, List.flatMap, List.map_ofFn]; rfl
  rw [List.length_append, h]; omega

theorem encNat_ne (m : ℕ) : encNat m ≠ [] := by simp [encNat]

theorem encList_ne {α : Type} (e : α → List Bool) (l : List α) : encList e l ≠ [] := by
  simp [encList, encNat]

theorem exists_lmc {n : ℕ} (w : Fin n → Fin n → ℕ) : ∃ b : Fin n → Bool, LocalMaxCut w b := by
  obtain ⟨b, hb⟩ := Finite.exists_max (cutValue w)
  exact ⟨b, fun q => hb _⟩

theorem maxcut_short : ∀ x, maxcutSearch.valid x → ∃ t, maxcutSearch.answer x t ∧ t.length ≤ x.length := by
  rintro x ⟨n, w, rfl⟩
  obtain ⟨b, hb⟩ := exists_lmc w
  refine ⟨List.ofFn b, ⟨n, w, rfl, b, rfl, hb⟩, ?_⟩
  have := encList_len_ge (encList encNat) (encList_ne encNat) (fun i => List.ofFn (w i))
  simp only [List.length_ofFn, encCut, List.length_append]
  omega

theorem nodemaxcut_short : ∀ x, nodeMaxCutSearch.valid x → ∃ t, nodeMaxCutSearch.answer x t ∧ t.length ≤ x.length := by
  rintro x ⟨G, hG, rfl⟩
  obtain ⟨b, hb⟩ := exists_lmc G.edgeW
  refine ⟨List.ofFn b, ⟨G, hG, rfl, b, rfl, hb⟩, ?_⟩
  have := encList_len_ge encNat encNat_ne G.wt
  simp only [List.length_ofFn, encNodeGraph, List.length_append]
  omega

end NF2dis

open NetworkEquilibriumCLS.LinearNash ConstrSOSP NF2dis in
theorem solution : ¬ NetworkEquilibriumCLS.LinearNash.SearchReduces
    NetworkEquilibriumCLS.LinearNash.circuitFlipSearch NetworkEquilibriumCLS.LinearNash.nodeMaxCutSearch :=
  no_reduce _ nodemaxcut_short
