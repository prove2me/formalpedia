-- Prove2me | solution 1 for MPCRO.circuits
-- status  : ACCEPTED   (prove)
-- author  : @axhoover
-- created : 2026-12-01T00:55:18.621965+00:00
-- url     : https://prove2.me/submissions/d3f3ae72-9df8-49f4-87df-f555d85cf6dc

import Definitions.hex_0e.hex_2b.Def_MPCRO

open MPCRO

namespace MPCROCircAux

variable {K : Type} [Field K]

lemma wires_nil (inp : List K) : (⟨[]⟩ : Circuit K).wires inp = inp := rfl

lemma wires_cons (g : Gate K) (gs : List (Gate K)) (inp : List K) :
    (⟨g :: gs⟩ : Circuit K).wires inp = (⟨gs⟩ : Circuit K).wires (inp ++ [g.eval inp]) := rfl

lemma wires_append (gs₁ gs₂ : List (Gate K)) (inp : List K) :
    (⟨gs₁ ++ gs₂⟩ : Circuit K).wires inp =
      (⟨gs₂⟩ : Circuit K).wires ((⟨gs₁⟩ : Circuit K).wires inp) := by
  simp [Circuit.wires, List.foldl_append]

lemma wires_length (gs : List (Gate K)) (inp : List K) :
    ((⟨gs⟩ : Circuit K).wires inp).length = inp.length + gs.length := by
  induction gs generalizing inp with
  | nil => simp [Circuit.wires]
  | cons g gs ih => rw [wires_cons, ih]; simp; ring

lemma wires_prefix (gs : List (Gate K)) (inp : List K) : inp <+: (⟨gs⟩ : Circuit K).wires inp := by
  induction gs generalizing inp with
  | nil => exact List.prefix_refl _
  | cons g gs ih => rw [wires_cons]; exact (List.prefix_append _ _).trans (ih _)

lemma getD_prefix {w w' : List K} (h : w <+: w') {i : ℕ} (hi : i < w.length) :
    w'.getD i 0 = w.getD i 0 := by
  obtain ⟨u, rfl⟩ := h
  rw [List.getD_append _ _ _ _ hi]

lemma getD_last (w : List K) (v : K) : (w ++ [v]).getD w.length 0 = v := by
  simp

lemma getD_snoc_lt (w : List K) (v : K) {i : ℕ} (hi : i < w.length) :
    (w ++ [v]).getD i 0 = w.getD i 0 := List.getD_append _ _ _ _ hi

/-- `a + z (b - a)` from wires `ev = a`, `od = b`, `z`, `cm1 = -1`; output at `o + 3`. -/
def pairGates (cm1 z ev od o : ℕ) : List (Gate K) :=
  [.mul cm1 ev, .add od o, .mul z (o + 1), .add ev (o + 2)]

lemma pair_spec (cm1 z ev od : ℕ) (w : List K) (hcm : cm1 < w.length) (hz : z < w.length)
    (hev : ev < w.length) (hod : od < w.length) (hm1 : w.getD cm1 0 = -1) :
    let w' := (⟨pairGates cm1 z ev od w.length⟩ : Circuit K).wires w
    w'.length = w.length + 4 ∧ w <+: w' ∧
      w'.getD (w.length + 3) 0 =
        w.getD ev 0 + w.getD z 0 * (w.getD od 0 - w.getD ev 0) := by
  intro w'
  refine ⟨by simp [w', wires_length, pairGates], wires_prefix _ _, ?_⟩
  simp only [w', pairGates, wires_cons, wires_nil, Gate.eval]
  have l1 : (w ++ [w.getD cm1 0 * w.getD ev 0]).length = w.length + 1 := by simp
  simp only [List.append_assoc, List.singleton_append]
  have hm1' : w[cm1] = -1 := by
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hcm] at hm1; exact hm1
  simp [List.getElem?_append_left, hcm, hz, hev, hod, hm1', List.getD_eq_getElem?_getD]
  exact Or.inl (by ring)

/-- `a + y - 2 a y` (xor on bits) from wires `p = a`, `y`, `cm2 = -2`; output at `o + 3`. -/
def xorGates (cm2 p y o : ℕ) : List (Gate K) :=
  [.mul p y, .mul cm2 o, .add p y, .add (o + 2) (o + 1)]

lemma xor_spec (cm2 p y : ℕ) (w : List K) (hcm : cm2 < w.length) (hp : p < w.length)
    (hy : y < w.length) (hm2 : w.getD cm2 0 = -2) :
    let w' := (⟨xorGates cm2 p y w.length⟩ : Circuit K).wires w
    w'.length = w.length + 4 ∧ w <+: w' ∧
      w'.getD (w.length + 3) 0 = w.getD p 0 + w.getD y 0 - 2 * (w.getD p 0 * w.getD y 0) := by
  intro w'
  refine ⟨by simp [w', wires_length, xorGates], wires_prefix _ _, ?_⟩
  simp only [w', xorGates, wires_cons, wires_nil, Gate.eval]
  simp only [List.append_assoc, List.singleton_append]
  have hm2' : w[cm2] = -2 := by
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hcm] at hm2; exact hm2
  simp [List.getElem?_append_left, hcm, hp, hy, hm2', List.getD_eq_getElem?_getD]
  ring

/-- One layer of the multiplexer tree: `P` pairs, pair `j` reading `pos (2j)`, `pos (2j+1)`. -/
def layerGates (cm1 z : ℕ) (pos : ℕ → ℕ) (o : ℕ) : ℕ → List (Gate K)
  | 0 => []
  | P + 1 => layerGates cm1 z pos o P ++ pairGates cm1 z (pos (2 * P)) (pos (2 * P + 1)) (o + 4 * P)

lemma layer_spec (cm1 z : ℕ) (pos : ℕ → ℕ) (P : ℕ) (w : List K) (hcm : cm1 < w.length)
    (hz : z < w.length) (hpos : ∀ j, j < 2 * P → pos j < w.length) (hm1 : w.getD cm1 0 = -1) :
    let w' := (⟨layerGates cm1 z pos w.length P⟩ : Circuit K).wires w
    w'.length = w.length + 4 * P ∧ w <+: w' ∧ ∀ j, j < P →
      w'.getD (w.length + 4 * j + 3) 0 = w.getD (pos (2 * j)) 0 +
        w.getD z 0 * (w.getD (pos (2 * j + 1)) 0 - w.getD (pos (2 * j)) 0) := by
  induction P with
  | zero => exact ⟨by simp [layerGates, wires_nil], by simp [layerGates, wires_nil], fun j hj => by omega⟩
  | succ P ih =>
    intro w'
    obtain ⟨h1, h2, h3⟩ := ih (fun j hj => hpos j (by omega))
    set u := (⟨layerGates cm1 z pos w.length P⟩ : Circuit K).wires w with hu
    have hw' : w' = (⟨pairGates cm1 z (pos (2 * P)) (pos (2 * P + 1)) u.length⟩ : Circuit K).wires u := by
      simp only [w', layerGates, wires_append, ← hu, h1]
    have hlt : ∀ i, i < w.length → i < u.length := fun i hi => by omega
    have hgu : ∀ i, i < w.length → u.getD i 0 = w.getD i 0 := fun i hi => getD_prefix h2 hi
    obtain ⟨k1, k2, k3⟩ := pair_spec (K := K) cm1 z (pos (2 * P)) (pos (2 * P + 1)) u (hlt _ hcm)
      (hlt _ hz) (hlt _ (hpos _ (by omega))) (hlt _ (hpos _ (by omega))) (by rw [hgu _ hcm, hm1])
    rw [← hw'] at k1 k2 k3
    refine ⟨by omega, h2.trans k2, fun j hj => ?_⟩
    rcases Nat.lt_succ_iff_lt_or_eq.1 hj with hj | rfl
    · rw [getD_prefix k2 (by omega), h3 j hj]
    · rw [show w.length + 4 * j + 3 = u.length + 3 by omega, k3, hgu _ hz,
        hgu _ (hpos _ (by omega)), hgu _ (hpos _ (by omega))]

/-- The multiplexer tree on `2^r` values at `pos`, selected by the bits at `zpos k, …`. -/
def muxGates (cm1 : ℕ) (zpos : ℕ → ℕ) : ℕ → ℕ → (ℕ → ℕ) → ℕ → List (Gate K)
  | _, 0, _, _ => []
  | k, r + 1, pos, o => layerGates cm1 (zpos k) pos o (2 ^ r) ++
      muxGates cm1 zpos (k + 1) r (fun j => o + 4 * j + 3) (o + 4 * 2 ^ r)

/-- The output wire of `muxGates`. -/
def muxOut : ℕ → (ℕ → ℕ) → ℕ → ℕ
  | 0, pos, _ => pos 0
  | r + 1, _, o => muxOut r (fun j => o + 4 * j + 3) (o + 4 * 2 ^ r)

/-- The value selected by bits `zb k, …, zb (k + r - 1)` (least significant first). -/
def bitsVal (zb : ℕ → Bool) (k r : ℕ) : ℕ := ∑ i ∈ Finset.range r, if zb (k + i) then 2 ^ i else 0

lemma bitsVal_lt (zb : ℕ → Bool) (k r : ℕ) : bitsVal zb k r < 2 ^ r := by
  induction r with
  | zero => simp [bitsVal]
  | succ r ih =>
    unfold bitsVal at *
    rw [Finset.sum_range_succ, pow_succ]
    split_ifs <;> omega

lemma bitsVal_succ (zb : ℕ → Bool) (k r : ℕ) :
    bitsVal zb k (r + 1) = (if zb k then 1 else 0) + 2 * bitsVal zb (k + 1) r := by
  unfold bitsVal
  rw [Finset.sum_range_succ', Finset.mul_sum]
  simp only [pow_zero, add_zero, pow_succ]
  rw [add_comm]
  congr 1
  apply Finset.sum_congr rfl; intro i _
  rw [show k + (i + 1) = k + 1 + i by ring]
  split_ifs <;> ring

lemma boolK_mux (zz : Bool) (a b : K) : a + boolK K zz * (b - a) = if zz then b else a := by
  cases zz <;> simp [boolK]

lemma mux_spec (cm1 : ℕ) (zpos : ℕ → ℕ) (zb : ℕ → Bool) (r : ℕ) :
    ∀ (k : ℕ) (pos : ℕ → ℕ) (w : List K), cm1 < w.length → w.getD cm1 0 = -1 →
    (∀ j, j < 2 ^ r → pos j < w.length) → (∀ i, i < r → zpos (k + i) < w.length) →
    (∀ i, i < r → w.getD (zpos (k + i)) 0 = boolK K (zb (k + i))) →
    let w' := (⟨muxGates cm1 zpos k r pos w.length⟩ : Circuit K).wires w
    w'.length + 4 = w.length + 4 * 2 ^ r ∧ w <+: w' ∧
      w'.getD (muxOut r pos w.length) 0 = w.getD (pos (bitsVal zb k r)) 0 := by
  induction r with
  | zero =>
    intro k pos w _ _ _ _ _
    simp [muxGates, muxOut, wires_nil, bitsVal]
  | succ r ih =>
    intro k pos w hcm hm1 hpos hz hzv w'
    have hz0 := hz 0 (by omega)
    simp only [add_zero] at hz0
    obtain ⟨h1, h2, h3⟩ := layer_spec (K := K) cm1 (zpos k) pos (2 ^ r) w hcm hz0
      (fun j hj => hpos j (by rw [pow_succ]; omega)) hm1
    set u := (⟨layerGates cm1 (zpos k) pos w.length (2 ^ r)⟩ : Circuit K).wires w with hu
    have hgu : ∀ i, i < w.length → u.getD i 0 = w.getD i 0 := fun i hi => getD_prefix h2 hi
    have hw' : w' = (⟨muxGates cm1 zpos (k + 1) r (fun j => w.length + 4 * j + 3) u.length⟩ :
        Circuit K).wires u := by
      simp only [w', muxGates, wires_append, ← hu, h1]
    obtain ⟨k1, k2, k3⟩ := ih (k + 1) (fun j => w.length + 4 * j + 3) u (by omega)
      (by rw [hgu _ hcm, hm1]) (fun j hj => by show w.length + 4 * j + 3 < u.length; omega)
      (fun i hi => by have := hz (i + 1) (by omega); rw [show k + 1 + i = k + (i + 1) by ring]; omega)
      (fun i hi => by
        rw [show k + 1 + i = k + (i + 1) by ring, hgu _ (hz _ (by omega)), hzv _ (by omega)])
    rw [← hw'] at k1 k2 k3
    refine ⟨by omega, h2.trans k2, ?_⟩
    have hmo : muxOut (r + 1) pos w.length =
        muxOut r (fun j => w.length + 4 * j + 3) u.length := by
      simp only [muxOut, h1]
    rw [hmo, k3]
    have hb := bitsVal_lt zb (k + 1) r
    have hzv0 := hzv 0 (by omega)
    simp only [add_zero] at hzv0
    rw [h3 _ hb, hzv0, boolK_mux, bitsVal_succ]
    cases zb k
    · simp
    · simp only [if_true]; rw [add_comm]

/-- Wires referenced by a gate. -/
def Refs (g : Gate K) (L : ℕ) : Prop :=
  match g with
  | .const _ => True
  | .add i j => i < L ∧ j < L
  | .mul i j => i < L ∧ j < L

lemma eval_append (g : Gate K) (w u : List K) (h : Refs g w.length) :
    g.eval (w ++ u) = g.eval w := by
  cases g with
  | const c => rfl
  | add i j =>
    simp only [Refs] at h
    simp only [Gate.eval, List.getD_append _ _ _ _ h.1, List.getD_append _ _ _ _ h.2]
  | mul i j =>
    simp only [Refs] at h
    simp only [Gate.eval, List.getD_append _ _ _ _ h.1, List.getD_append _ _ _ _ h.2]

lemma wires_indep (gs : List (Gate K)) (w : List K) (h : ∀ g ∈ gs, Refs g w.length) :
    ∀ u : List K, (⟨gs⟩ : Circuit K).wires (w ++ u) = w ++ u ++ gs.map (Gate.eval w) := by
  induction gs with
  | nil => intro u; simp [wires_nil]
  | cons g gs ih =>
    intro u
    rw [wires_cons, eval_append g w u (h g (by simp)), List.append_assoc,
      ih (fun g' hg' => h g' (by simp [hg'])) (u ++ [g.eval w])]
    simp

lemma wires_indep_getD (gs : List (Gate K)) (w : List K) (h : ∀ g ∈ gs, Refs g w.length)
    (a : ℕ) (ha : a < gs.length) :
    ((⟨gs⟩ : Circuit K).wires w).getD (w.length + a) 0 = (gs[a]'ha).eval w := by
  have := wires_indep gs w h []
  simp only [List.append_nil] at this
  rw [this, List.getD_append_right _ _ _ _ (by omega)]
  simp [ha]

/-- Layout of the concatenated encodings of the parties' inputs. -/
lemma flatMap_getD {n E : ℕ} (L : Fin n → List K) (hL : ∀ c, (L c).length = E) :
    ((List.finRange n).flatMap L).length = n * E ∧
    ∀ (c : Fin n) (j : ℕ), j < E → ((List.finRange n).flatMap L).getD (c * E + j) 0 = (L c).getD j 0 := by
  induction n with
  | zero => exact ⟨by simp, fun c => c.elim0⟩
  | succ n ih =>
    obtain ⟨ih1, ih2⟩ := ih (fun c => L c.succ) (fun c => hL c.succ)
    rw [List.finRange_succ, List.flatMap_cons, List.flatMap_map]
    refine ⟨by simp only [List.length_append, hL, Function.comp_def] at ih1 ⊢; rw [ih1]; ring, ?_⟩
    intro c j hj
    refine Fin.cases ?_ (fun c => ?_) c
    · simp only [Fin.val_zero, zero_mul, zero_add]
      rw [List.getD_append _ _ _ _ (by rw [hL]; exact hj)]
    · rw [List.getD_append_right _ _ _ _ (by rw [hL]; simp; nlinarith)]
      simp only [hL, Fin.val_succ]
      rw [show (c + 1) * E + j - E = c * E + j by rw [add_mul, one_mul]; omega]
      exact ih2 c j hj

lemma ofBits_eq_bitsVal {m : ℕ} (z : Fin m → Bool) :
    ofBits z = bitsVal (fun i => if h : i < m then z ⟨i, h⟩ else false) 0 m := by
  unfold ofBits bitsVal
  rw [← Fin.sum_univ_eq_sum_range]
  apply Finset.sum_congr rfl; intro k _
  simp [k.2]

lemma two_pow_clog_le (x : ℕ) (hx : 1 ≤ x) : 2 ^ Nat.clog 2 x ≤ 2 * x := by
  rcases Nat.lt_or_ge 1 x with h | h
  · have h1 := Nat.pow_pred_clog_lt_self (b := 2) (by norm_num) h
    have h2 : 0 < Nat.clog 2 x := Nat.clog_pos (by norm_num) h
    calc 2 ^ Nat.clog 2 x = 2 * 2 ^ (Nat.clog 2 x).pred := by
          rw [← pow_succ']; congr 1; exact (Nat.succ_pred_eq_of_pos h2).symm
      _ ≤ 2 * x := by omega
  · have : x = 1 := by omega
    subst this; simp

lemma layerGates_length (cm1 z : ℕ) (pos : ℕ → ℕ) (o P : ℕ) :
    (layerGates (K := K) cm1 z pos o P).length = 4 * P := by
  induction P with
  | zero => rfl
  | succ P ih => simp [layerGates, ih, pairGates]; ring

lemma muxGates_length (cm1 : ℕ) (zpos : ℕ → ℕ) (r : ℕ) :
    ∀ k pos o, (muxGates (K := K) cm1 zpos k r pos o).length + 4 = 4 * 2 ^ r := by
  induction r with
  | zero => intro k pos o; simp [muxGates]
  | succ r ih =>
    intro k pos o
    simp only [muxGates, List.length_append, layerGates_length]
    have := ih (k + 1) (fun j => o + 4 * j + 3) (o + 4 * 2 ^ r)
    rw [pow_succ]; omega

lemma hmEnc_spec (t ℓ : ℕ) (x : HMIn t ℓ K) :
    (hmEnc t ℓ K x).length = ℓ + Nat.clog 2 (t * ℓ) ∧
    (∀ q (hq : q < ℓ), (hmEnc t ℓ K x).getD q 0 = x.1 ⟨q, hq⟩) ∧
    (∀ i (h : i < Nat.clog 2 (t * ℓ)), (hmEnc t ℓ K x).getD (ℓ + i) 0 = boolK K (x.2 ⟨i, h⟩)) := by
  refine ⟨by simp [hmEnc], fun q hq => ?_, fun i hi => ?_⟩
  · simp only [hmEnc]
    rw [List.getD_append _ _ _ _ (by simp; exact hq)]
    simp [hq]
  · simp only [hmEnc]
    rw [List.getD_append_right _ _ _ _ (by simp)]
    simp [hi]

theorem hm_circuit (n t ℓ : ℕ) (ht : 1 ≤ t) (htn : t + 1 ≤ n) (hℓ : 1 ≤ ℓ) :
    ∃ C : Circuit K, C.size ≤ 100 * t * ℓ ∧ C.Computes (hmEnc t ℓ K) (hmSelect n t ℓ K) := by
  set m := Nat.clog 2 (t * ℓ) with hm
  set E := ℓ + m with hE
  set I := n * E with hI
  let zpos : ℕ → ℕ := fun k => (n - 1) * E + ℓ + k
  let pos0 : ℕ → ℕ := fun j => if j < t * ℓ then (j / ℓ) * E + j % ℓ else I + 1
  let gs : List (Gate K) := [.const (-1), .const 0] ++ muxGates I zpos 0 m pos0 (I + 2)
  have hpow : 2 ^ m ≤ 2 * (t * ℓ) := two_pow_clog_le _ (Nat.one_le_iff_ne_zero.2 (by positivity))
  refine ⟨⟨gs⟩, ?_, fun a => if (a : ℕ) + 1 = n then muxOut m pos0 (I + 2) else I + 1, ?_⟩
  · have := muxGates_length (K := K) I zpos m 0 pos0 (I + 2)
    simp only [Circuit.size, gs, List.length_append, List.length_cons, List.length_nil]
    nlinarith
  intro x a
  obtain ⟨hlen, hget⟩ := flatMap_getD (E := E) (fun c => hmEnc t ℓ K (x c))
    (fun c => (hmEnc_spec t ℓ (x c)).1)
  set inp := (List.finRange n).flatMap fun c => hmEnc t ℓ K (x c) with hinp
  set w0 := inp ++ [(-1 : K), 0] with hw0
  have hw0len : w0.length = I + 2 := by simp [w0, hlen, I]
  have hwires : (⟨gs⟩ : Circuit K).wires inp =
      (⟨muxGates I zpos 0 m pos0 w0.length⟩ : Circuit K).wires w0 := by
    simp only [gs, wires_append, hw0len]
    congr 1
    simp [Circuit.wires, w0, Gate.eval]
  have hw0in : ∀ i, i < I → w0.getD i 0 = inp.getD i 0 := fun i hi =>
    List.getD_append _ _ _ _ (by rw [hlen]; exact hi)
  have hw0I : w0.getD I 0 = -1 := by
    rw [hw0, List.getD_append_right _ _ _ _ (by rw [hlen])]; simp [hlen, I]
  have hw0I1 : w0.getD (I + 1) 0 = 0 := by
    rw [hw0, List.getD_append_right _ _ _ _ (by rw [hlen]; omega)]; simp [hlen, I]
  have hn1 : n - 1 < n := by omega
  let zb : ℕ → Bool := fun i => if h : i < m then (x ⟨n - 1, hn1⟩).2 ⟨i, h⟩ else false
  have hEpos : (n - 1) * E + E = n * E := by
    rw [← Nat.succ_mul, Nat.succ_eq_add_one, Nat.sub_add_cancel (by omega)]
  have hposlt : ∀ j, j < t * ℓ → (j / ℓ) * E + j % ℓ < I ∧ j / ℓ < n := by
    intro j hj
    have h1 : j / ℓ < t := Nat.div_lt_of_lt_mul (by rwa [mul_comm])
    have h2 : j % ℓ < ℓ := Nat.mod_lt _ (by omega)
    have h3 : (j / ℓ + 1) * E ≤ n * E := Nat.mul_le_mul_right _ (by omega)
    refine ⟨?_, by omega⟩
    rw [add_mul, one_mul] at h3; omega
  obtain ⟨k1, k2, k3⟩ := mux_spec (K := K) I zpos zb m 0 pos0 w0 (by omega) hw0I
    (fun j hj => by
      simp only [pos0]; split_ifs with h
      · have := (hposlt j h).1; omega
      · omega)
    (fun i hi => by simp only [zpos, zero_add]; omega)
    (fun i hi => by
      simp only [zpos, zero_add]
      rw [hw0in _ (by omega), show (n - 1) * E + ℓ + i = (⟨n - 1, hn1⟩ : Fin n) * E + (ℓ + i) by
        simp; ring, hget _ _ (by omega), (hmEnc_spec t ℓ (x ⟨n - 1, hn1⟩)).2.2 i hi]
      simp [zb, hi])
  rw [← hwires] at k1 k2 k3
  by_cases ha : (a : ℕ) + 1 = n
  · have haeq : a = ⟨n - 1, hn1⟩ := Fin.ext (by simp; omega)
    simp only [ha, if_true]
    show ((⟨gs⟩ : Circuit K).wires inp).getD (muxOut m pos0 (I + 2)) 0 = _
    rw [hw0len] at k3; rw [k3]
    unfold hmSelect
    rw [if_pos ha, ofBits_eq_bitsVal, haeq]
    unfold concatEntry
    set j := bitsVal (fun i => if h : i < m then (x ⟨n - 1, hn1⟩).2 ⟨i, h⟩ else false) 0 m
    by_cases hj : j < t * ℓ
    · rw [dif_pos hj]
      simp only [pos0, if_pos hj]
      obtain ⟨hp1, hp2⟩ := hposlt j hj
      rw [hw0in _ hp1, show j / ℓ * E + j % ℓ = (⟨j / ℓ, hp2⟩ : Fin n) * E + j % ℓ from rfl,
        hget _ _ (by have := Nat.mod_lt j (show ℓ > 0 by omega); omega),
        (hmEnc_spec t ℓ _).2.1 _ (Nat.mod_lt j (by omega))]
      have hd : ((finProdFinEquiv.symm ⟨j, hj⟩).1 : ℕ) = j / ℓ := by simp [Fin.coe_divNat]
      have hm' : ((finProdFinEquiv.symm ⟨j, hj⟩).2 : ℕ) = j % ℓ := by simp [Fin.coe_modNat]
      rw [dif_pos (by rw [hd]; exact hp2)]
      congr 2 <;> first | exact Fin.ext hd.symm | exact Fin.ext hm'.symm
    · rw [dif_neg hj]
      simp only [pos0, if_neg hj]
      exact hw0I1
  · simp only [ha, if_false]
    show ((⟨gs⟩ : Circuit K).wires inp).getD (I + 1) 0 = _
    rw [getD_prefix k2 (by omega), hw0I1]
    unfold hmSelect
    rw [if_neg ha]

/-- Position of the running xor after `c` steps. -/
def accPos (inPos : ℕ → ℕ) (o : ℕ) : ℕ → ℕ
  | 0 => inPos 0
  | c + 1 => o + 4 * c + 3

/-- xor of the bits at `inPos 0, …, inPos c`. -/
def xorChain (cm2 : ℕ) (inPos : ℕ → ℕ) (o : ℕ) : ℕ → List (Gate K)
  | 0 => []
  | c + 1 => xorChain cm2 inPos o c ++ xorGates cm2 (accPos inPos o c) (inPos (c + 1)) (o + 4 * c)

/-- Parity of `yb 0, …, yb c`. -/
def par (yb : ℕ → Bool) : ℕ → Bool
  | 0 => yb 0
  | c + 1 => xor (par yb c) (yb (c + 1))

lemma boolK_xor (a b : Bool) :
    boolK K a + boolK K b - 2 * (boolK K a * boolK K b) = boolK K (xor a b) := by
  cases a <;> cases b <;> simp [boolK] <;> ring

lemma xorChain_length (cm2 : ℕ) (inPos : ℕ → ℕ) (o c : ℕ) :
    (xorChain (K := K) cm2 inPos o c).length = 4 * c := by
  induction c with
  | zero => rfl
  | succ c ih => simp [xorChain, ih, xorGates]; ring

lemma xorChain_spec (cm2 : ℕ) (inPos : ℕ → ℕ) (yb : ℕ → Bool) (c : ℕ) (w : List K)
    (hcm : cm2 < w.length) (hm2 : w.getD cm2 0 = -2)
    (hin : ∀ i, i ≤ c → inPos i < w.length ∧ w.getD (inPos i) 0 = boolK K (yb i)) :
    let w' := (⟨xorChain cm2 inPos w.length c⟩ : Circuit K).wires w
    w'.length = w.length + 4 * c ∧ w <+: w' ∧ accPos inPos w.length c < w.length + 4 * c ∧
      w'.getD (accPos inPos w.length c) 0 = boolK K (par yb c) := by
  induction c with
  | zero =>
    obtain ⟨h1, h2⟩ := hin 0 le_rfl
    refine ⟨by simp [xorChain, wires_nil], by simp [xorChain, wires_nil], by simp [accPos]; omega, ?_⟩
    simp only [xorChain, wires_nil, accPos, par]
    exact h2
  | succ c ih =>
    intro w'
    obtain ⟨h1, h2, h3, h4⟩ := ih (fun i hi => hin i (by omega))
    set u := (⟨xorChain cm2 inPos w.length c⟩ : Circuit K).wires w with hu
    have hgu : ∀ i, i < w.length → u.getD i 0 = w.getD i 0 := fun i hi => getD_prefix h2 hi
    have hw' : w' = (⟨xorGates cm2 (accPos inPos w.length c) (inPos (c + 1)) u.length⟩ :
        Circuit K).wires u := by
      simp only [w', xorChain, wires_append, ← hu, h1]
    obtain ⟨hy1, hy2⟩ := hin (c + 1) le_rfl
    obtain ⟨k1, k2, k3⟩ := xor_spec (K := K) cm2 (accPos inPos w.length c) (inPos (c + 1)) u
      (by omega) (by omega) (by omega) (by rw [hgu _ hcm, hm2])
    rw [← hw'] at k1 k2 k3
    refine ⟨by omega, h2.trans k2, by simp only [accPos]; omega, ?_⟩
    rw [show accPos inPos w.length (c + 1) = u.length + 3 by simp only [accPos]; omega, k3, h4,
      hgu _ hy1, hy2, boolK_xor]
    rfl

/-- `m` xor chains, chain `k` over the bits at `inPos k 0, …, inPos k s`. -/
def xorAll (cm2 : ℕ) (inPos : ℕ → ℕ → ℕ) (s o : ℕ) : ℕ → List (Gate K)
  | 0 => []
  | k + 1 => xorAll cm2 inPos s o k ++ xorChain cm2 (inPos k) (o + 4 * (s * k)) s

lemma xorAll_length (cm2 : ℕ) (inPos : ℕ → ℕ → ℕ) (s o kk : ℕ) :
    (xorAll (K := K) cm2 inPos s o kk).length = 4 * (s * kk) := by
  induction kk with
  | zero => rfl
  | succ k ih => simp [xorAll, ih, xorChain_length]; ring

lemma xorAll_spec (cm2 : ℕ) (inPos : ℕ → ℕ → ℕ) (yb : ℕ → ℕ → Bool) (s kk : ℕ) (w : List K)
    (hcm : cm2 < w.length) (hm2 : w.getD cm2 0 = -2)
    (hin : ∀ k i, k < kk → i ≤ s → inPos k i < w.length ∧
      w.getD (inPos k i) 0 = boolK K (yb k i)) :
    let w' := (⟨xorAll cm2 inPos s w.length kk⟩ : Circuit K).wires w
    w'.length = w.length + 4 * (s * kk) ∧ w <+: w' ∧ ∀ k, k < kk →
      accPos (inPos k) (w.length + 4 * (s * k)) s < w.length + 4 * (s * kk) ∧
      w'.getD (accPos (inPos k) (w.length + 4 * (s * k)) s) 0 = boolK K (par (yb k) s) := by
  induction kk with
  | zero => simp [xorAll, wires_nil]
  | succ kk ih =>
    intro w'
    obtain ⟨h1, h2, h3⟩ := ih (fun k i hk hi => hin k i (by omega) hi)
    set u := (⟨xorAll cm2 inPos s w.length kk⟩ : Circuit K).wires w with hu
    have hgu : ∀ i, i < w.length → u.getD i 0 = w.getD i 0 := fun i hi => getD_prefix h2 hi
    have hw' : w' = (⟨xorChain cm2 (inPos kk) u.length s⟩ : Circuit K).wires u := by
      simp only [w', xorAll, wires_append, ← hu, h1]
    obtain ⟨k1, k2, k3, k4⟩ := xorChain_spec (K := K) cm2 (inPos kk) (yb kk) s u (by omega)
      (by rw [hgu _ hcm, hm2])
      (fun i hi => by
        obtain ⟨a1, a2⟩ := hin kk i (by omega) hi
        exact ⟨by omega, by rw [hgu _ a1, a2]⟩)
    rw [← hw'] at k1 k2 k4
    have hsk : s * (kk + 1) = s * kk + s := by ring
    refine ⟨by rw [k1, h1, hsk]; ring, h2.trans k2, fun k hk => ?_⟩
    rcases Nat.lt_succ_iff_lt_or_eq.1 hk with hk | rfl
    · obtain ⟨a1, a2⟩ := h3 k hk
      refine ⟨by rw [hsk]; omega, ?_⟩
      rw [getD_prefix k2 (by omega), a2]
    · rw [h1] at k3 k4
      exact ⟨by rw [hsk]; omega, k4⟩

lemma par_eq {n : ℕ} (z : Fin n → Bool) (hn : 1 ≤ n) :
    decide ((Finset.univ.filter fun a => z a = true).card % 2 = 1) =
      par (fun i => if h : i < n then z ⟨i, h⟩ else false) (n - 1) := by
  set yb : ℕ → Bool := fun i => if h : i < n then z ⟨i, h⟩ else false
  have hcard : (Finset.univ.filter fun a => z a = true).card =
      ∑ i ∈ Finset.range n, if yb i then 1 else 0 := by
    rw [Finset.card_filter, ← Fin.sum_univ_eq_sum_range (fun i => if yb i then 1 else 0)]
    apply Finset.sum_congr rfl; intro a _
    simp [yb, a.2]
  have key : ∀ c, decide ((∑ i ∈ Finset.range (c + 1), if yb i then 1 else 0) % 2 = 1) = par yb c := by
    intro c
    induction c with
    | zero => rw [zero_add, Finset.sum_range_one]; cases h : yb 0 <;> simp [par, h]
    | succ c ih =>
      rw [Finset.sum_range_succ, par, ← ih]
      generalize (∑ i ∈ Finset.range (c + 1), if yb i then 1 else 0) = S
      cases yb (c + 1) <;> rcases Nat.mod_two_eq_zero_or_one S with h | h <;> simp [h, Nat.add_mod]
  rw [hcard, ← key, Nat.sub_add_cancel hn]

lemma muxOut_lt (r : ℕ) : ∀ (pos : ℕ → ℕ) (o : ℕ), (∀ j, j < 2 ^ r → pos j < o) →
    muxOut r pos o + 4 < o + 4 * 2 ^ r := by
  induction r with
  | zero => intro pos o h; have := h 0 (by norm_num); simp [muxOut]; omega
  | succ r ih =>
    intro pos o h
    have := ih (fun j => o + 4 * j + 3) (o + 4 * 2 ^ r) (fun j hj => by omega)
    simp only [muxOut]; rw [pow_succ]; omega

lemma selEnc_spec (n ℓ : ℕ) (x : SelIn n ℓ K) :
    (selEnc n ℓ K x).length = ℓ + Nat.clog 2 (n * ℓ) + 1 ∧
    (∀ q (hq : q < ℓ), (selEnc n ℓ K x).getD q 0 = x.1 ⟨q, hq⟩) ∧
    (∀ i (h : i < Nat.clog 2 (n * ℓ)), (selEnc n ℓ K x).getD (ℓ + i) 0 = boolK K (x.2.1 ⟨i, h⟩)) ∧
    (selEnc n ℓ K x).getD (ℓ + Nat.clog 2 (n * ℓ)) 0 = boolK K x.2.2 := by
  refine ⟨by simp [selEnc]; ring, fun q hq => ?_, fun i hi => ?_, ?_⟩
  · simp only [selEnc, List.append_assoc]
    rw [List.getD_append _ _ _ _ (by simp; exact hq)]
    simp [hq]
  · simp only [selEnc, List.append_assoc]
    rw [List.getD_append_right _ _ _ _ (by simp), List.getD_append _ _ _ _ (by simp; exact hi)]
    simp [hi]
  · simp only [selEnc, List.append_assoc]
    rw [List.getD_append_right _ _ _ _ (by simp), List.getD_append_right _ _ _ _ (by simp)]
    simp

theorem sel_circuit (n ℓ : ℕ) (hn : 2 ≤ n) (hnl : n ≤ 2 ^ ℓ) :
    ∃ C : Circuit K, C.size ≤ 100 * n * ℓ ∧ C.Computes (selEnc n ℓ K) (select n ℓ K) := by
  have hℓ : 1 ≤ ℓ := by
    rcases Nat.eq_zero_or_pos ℓ with h | h
    · subst h; simp at hnl; omega
    · exact h
  set m := Nat.clog 2 (n * ℓ) with hm
  set E := ℓ + m + 1 with hE
  set I := n * E with hI
  set s := n - 1 with hs
  let inPos : ℕ → ℕ → ℕ := fun k i => i * E + ℓ + k
  let o₁ := I + 3
  let Zpos : ℕ → ℕ := fun k => accPos (inPos k) (o₁ + 4 * (s * k)) s
  let o₂ := o₁ + 4 * (s * m)
  let pos0 : ℕ → ℕ := fun j => if j < n * ℓ then (j / ℓ) * E + j % ℓ else I + 2
  let M := muxOut m pos0 o₂
  let o₃ := o₂ + 4 * 2 ^ m - 4
  let outs : List (Gate K) := List.ofFn fun a : Fin n => Gate.mul (a * E + ℓ + m) M
  let gs : List (Gate K) := [.const (-2), .const (-1), .const 0] ++ xorAll I inPos s o₁ m ++
    muxGates (I + 1) Zpos 0 m pos0 o₂ ++ outs
  have hpow : 2 ^ m ≤ 2 * (n * ℓ) := two_pow_clog_le _ (by nlinarith)
  have hm2 : m ≤ 2 * ℓ := by
    apply Nat.clog_le_of_le_pow
    have h1 : ℓ < 2 ^ ℓ := Nat.lt_two_pow_self
    calc n * ℓ ≤ 2 ^ ℓ * 2 ^ ℓ := Nat.mul_le_mul hnl h1.le
      _ = 2 ^ (2 * ℓ) := by rw [← pow_add]; ring_nf
  have hpow1 : 1 ≤ 2 ^ m := Nat.one_le_two_pow
  refine ⟨⟨gs⟩, ?_, fun a => o₃ + a, ?_⟩
  · have hmux := muxGates_length (K := K) (I + 1) Zpos m 0 pos0 o₂
    simp only [Circuit.size, gs, outs, List.length_append, List.length_cons, List.length_nil,
      xorAll_length, List.length_ofFn]
    have hsm : s * m ≤ n * (2 * ℓ) := Nat.mul_le_mul (by omega) hm2
    have hnl2 : n ≤ n * ℓ := Nat.le_mul_of_pos_right _ hℓ
    generalize (muxGates (K := K) (I + 1) Zpos 0 m pos0 o₂).length = L at hmux ⊢
    nlinarith
  intro x a
  obtain ⟨hlen, hget⟩ := flatMap_getD (E := E) (fun c => selEnc n ℓ K (x c))
    (fun c => (selEnc_spec n ℓ (x c)).1)
  set inp := (List.finRange n).flatMap fun c => selEnc n ℓ K (x c) with hinp
  set w0 := inp ++ [(-2 : K), -1, 0] with hw0
  have hw0len : w0.length = I + 3 := by simp [w0, hlen, I]
  have hw0in : ∀ i, i < I → w0.getD i 0 = inp.getD i 0 := fun i hi =>
    List.getD_append _ _ _ _ (by rw [hlen]; exact hi)
  have hw0I : w0.getD I 0 = -2 := by
    rw [hw0, List.getD_append_right _ _ _ _ (by rw [hlen])]; simp [hlen, I]
  have hw0I1 : w0.getD (I + 1) 0 = -1 := by
    rw [hw0, List.getD_append_right _ _ _ _ (by rw [hlen]; omega)]; simp [hlen, I]
  have hw0I2 : w0.getD (I + 2) 0 = 0 := by
    rw [hw0, List.getD_append_right _ _ _ _ (by rw [hlen]; omega)]; simp [hlen, I]
  -- the xor part
  let Z : Fin m → Bool := fun k =>
    decide ((Finset.univ.filter fun c => (x c).2.1 k = true).card % 2 = 1)
  let yb : ℕ → ℕ → Bool := fun k i => if h : i < n ∧ k < m then (x ⟨i, h.1⟩).2.1 ⟨k, h.2⟩ else false
  have hEi : ∀ i, i < n → i * E + E ≤ I := fun i hi => by
    have := Nat.mul_le_mul_right E (show i + 1 ≤ n by omega); rw [add_mul, one_mul] at this; omega
  obtain ⟨x1, x2, x3⟩ := xorAll_spec (K := K) I inPos yb s m w0 (by omega) hw0I
    (fun k i hk hi => by
      have hin : i < n := by omega
      have := hEi i hin
      refine ⟨by simp only [inPos]; omega, ?_⟩
      rw [hw0in _ (by simp only [inPos]; omega),
        show inPos k i = (⟨i, hin⟩ : Fin n) * E + (ℓ + k) by simp only [inPos]; ring,
        hget _ _ (by omega), (selEnc_spec n ℓ (x ⟨i, hin⟩)).2.2.1 k hk]
      simp [yb, hin, hk])
  rw [hw0len] at x1 x2 x3
  set w1 := (⟨xorAll I inPos s (I + 3) m⟩ : Circuit K).wires w0 with hw1
  have hZ : ∀ k (hk : k < m), w1.getD (Zpos k) 0 = boolK K (Z ⟨k, hk⟩) := by
    intro k hk
    rw [(x3 k hk).2]
    congr 1
    have := par_eq (fun c : Fin n => (x c).2.1 ⟨k, hk⟩) (by omega)
    simp only [Z]
    rw [this]
    congr 1
    funext i
    by_cases hi : i < n <;> simp [yb, hi, hk]
  -- the multiplexer
  let zb : ℕ → Bool := fun i => if h : i < m then Z ⟨i, h⟩ else false
  have hgw1 : ∀ i, i < I + 3 → w1.getD i 0 = w0.getD i 0 := fun i hi =>
    getD_prefix x2 (by omega)
  have hposlt : ∀ j, j < n * ℓ → (j / ℓ) * E + j % ℓ < I ∧ j / ℓ < n := by
    intro j hj
    have h1 : j / ℓ < n := Nat.div_lt_of_lt_mul (by rwa [mul_comm])
    have h2 : j % ℓ < ℓ := Nat.mod_lt _ (by omega)
    have h3 := hEi _ h1
    refine ⟨?_, h1⟩
    generalize j / ℓ = d at h1 h3 ⊢
    generalize j % ℓ = r at h2 ⊢
    omega
  obtain ⟨k1, k2, k3⟩ := mux_spec (K := K) (I + 1) Zpos zb m 0 pos0 w1 (by omega)
    (by rw [hgw1 _ (by omega), hw0I1])
    (fun j hj => by
      simp only [pos0]; split_ifs with h
      · have := (hposlt j h).1; omega
      · omega)
    (fun i hi => by
      simp only [zero_add]
      show accPos (inPos i) (I + 3 + 4 * (s * i)) s < w1.length
      have := (x3 i hi).1; omega)
    (fun i hi => by simp only [zero_add, zb, dif_pos hi]; exact hZ i hi)
  rw [x1] at k1 k2 k3
  set w2 := (⟨muxGates (I + 1) Zpos 0 m pos0 (I + 3 + 4 * (s * m))⟩ : Circuit K).wires w1 with hw2
  have ho₂ : o₂ = I + 3 + 4 * (s * m) := rfl
  have hM : M = muxOut m pos0 o₂ := rfl
  have ho₃ : o₃ = o₂ + 4 * 2 ^ m - 4 := rfl
  have hMlt : M < w2.length := by
    have := muxOut_lt m pos0 o₂ (fun j hj => by
      simp only [pos0]; split_ifs with h
      · have := (hposlt j h).1; omega
      · omega)
    have h2 : M + 4 < I + 3 + 4 * (s * m) + 4 * 2 ^ m := this
    have h3 := k1
    omega
  -- assemble
  have hwires : (⟨gs⟩ : Circuit K).wires inp = (⟨outs⟩ : Circuit K).wires w2 := by
    simp only [gs, wires_append]
    congr 1; congr 1
    · congr 1; simp [Circuit.wires, w0, Gate.eval]
  have hrefs : ∀ g ∈ outs, Refs g w2.length := by
    intro g hg
    obtain ⟨c, rfl⟩ := List.mem_ofFn.1 hg
    have := hEi c c.2
    exact ⟨by omega, hMlt⟩
  have hw2len : w2.length = o₃ := by omega
  show ((⟨gs⟩ : Circuit K).wires inp).getD (o₃ + a) 0 = _
  rw [hwires, ← hw2len, wires_indep_getD outs w2 hrefs a (by simp [outs])]
  simp only [outs, List.getElem_ofFn, Gate.eval]
  have hb := hEi a a.2
  rw [getD_prefix k2 (by omega), hgw1 _ (by omega), hw0in _ (by omega),
    show (a : ℕ) * E + ℓ + m = a * E + (ℓ + m) by ring, hget _ _ (by omega),
    (selEnc_spec n ℓ (x a)).2.2.2, k3]
  unfold select
  simp only []
  rw [ofBits_eq_bitsVal]
  set j := bitsVal zb 0 m with hj
  unfold concatEntry
  cases hba : (x a).2.2
  · simp [boolK]
  simp only [boolK, if_true, one_mul]
  by_cases hjl : j < n * ℓ
  · rw [dif_pos hjl]
    simp only [pos0, if_pos hjl]
    obtain ⟨hp1, hp2⟩ := hposlt j hjl
    rw [hgw1 _ (by omega), hw0in _ hp1,
      show j / ℓ * E + j % ℓ = (⟨j / ℓ, hp2⟩ : Fin n) * E + j % ℓ from rfl,
      hget _ _ (by have := Nat.mod_lt j (show ℓ > 0 by omega); omega),
      (selEnc_spec n ℓ _).2.1 _ (Nat.mod_lt j (by omega))]
    have hd : ((finProdFinEquiv.symm ⟨j, hjl⟩).1 : ℕ) = j / ℓ := by simp [Fin.coe_divNat]
    have hm' : ((finProdFinEquiv.symm ⟨j, hjl⟩).2 : ℕ) = j % ℓ := by simp [Fin.coe_modNat]
    congr 2 <;> first | exact Fin.ext hd.symm | exact Fin.ext hm'.symm
  · rw [dif_neg hjl]
    simp only [pos0, if_neg hjl]
    rw [hgw1 _ (by omega), hw0I2]

end MPCROCircAux

open MPCROCircAux in
theorem solution (K : Type) [Field K] :
    (∀ n ℓ : ℕ, 2 ≤ n → n ≤ 2 ^ ℓ →
      ∃ C : Circuit K, C.size ≤ 100 * n * ℓ ∧ C.Computes (selEnc n ℓ K) (select n ℓ K)) ∧
    (∀ n t ℓ : ℕ, 1 ≤ t → t + 1 ≤ n → 1 ≤ ℓ →
      ∃ C : Circuit K, C.size ≤ 100 * t * ℓ ∧ C.Computes (hmEnc t ℓ K) (hmSelect n t ℓ K)) :=
  ⟨fun n ℓ h1 h2 => sel_circuit n ℓ h1 h2, fun n t ℓ h1 h2 h3 => hm_circuit n t ℓ h1 h2 h3⟩

