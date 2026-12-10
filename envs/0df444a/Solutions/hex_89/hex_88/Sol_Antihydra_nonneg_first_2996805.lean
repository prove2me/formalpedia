-- Prove2me | solution 1 for Antihydra.nonneg_first_2996805
-- status  : ACCEPTED   (prove)
-- author  : @ichxorya
-- created : 2026-12-10T00:47:51.432799+00:00
-- url     : https://prove2.me/submissions/b42f5be5-20ca-4e39-9a0b-e4b094f663aa

import Definitions.hex_8e.hex_be.Def_AntihydraRun

namespace AntihydraNonneg2996805
open AntihydraRun


theorem run_add (j k a c : Nat) :
    run (j + k) a c = (run j a c).bind (fun p => run k p.1 p.2) := by
  induction j generalizing a c with
  | zero => simp [run]
  | succ j ih =>
    rw [show j + 1 + k = (j + k) + 1 by omega]
    simp only [run]
    split
    · exact ih _ _
    · split
      · rfl
      · exact ih _ _


theorem sound_aux'
    (a : Nat → Nat) (b : Nat → Int)
    (a_rec : ∀ n, a (n + 1) = (3 * a n) / 2)
    (b_rec : ∀ n, b (n + 1) = if a n % 2 = 0 then b n + 2 else b n - 1) :
    ∀ k n c p, AntihydraRun.run k (a n) c = some p → b n = (c : Int) →
      (∀ m, m ≤ k → b (n + m) ≥ 0) ∧ a (n + k) = p.1 ∧ b (n + k) = (p.2 : Int) := by
  intro k
  induction k with
  | zero =>
    intro n c p h hb
    simp only [AntihydraRun.run, Option.some.injEq] at h
    subst h
    refine ⟨fun m hm => ?_, rfl, hb⟩
    have : m = 0 := by omega
    subst this; simp [hb]
  | succ k ih =>
    intro n c p h hb
    simp only [AntihydraRun.run] at h
    by_cases he : a n % 2 = 0
    · rw [if_pos he, ← a_rec] at h
      have hb' : b (n + 1) = ((c + 2 : Nat) : Int) := by rw [b_rec, if_pos he, hb]; omega
      obtain ⟨h1, h2, h3⟩ := ih (n + 1) (c + 2) p h hb'
      refine ⟨fun m hm => ?_, by rw [← h2]; congr 1; omega, by rw [← h3]; congr 1; omega⟩
      rcases m with _ | m
      · simp [hb]
      · have := h1 m (by omega); rwa [show n + 1 + m = n + (m + 1) by omega] at this
    · rw [if_neg he] at h
      by_cases hc : c = 0
      · rw [if_pos hc] at h; exact absurd h (by simp)
      rw [if_neg hc, ← a_rec] at h
      have hb' : b (n + 1) = ((c - 1 : Nat) : Int) := by rw [b_rec, if_neg he, hb]; omega
      obtain ⟨h1, h2, h3⟩ := ih (n + 1) (c - 1) p h hb'
      refine ⟨fun m hm => ?_, by rw [← h2]; congr 1; omega, by rw [← h3]; congr 1; omega⟩
      rcases m with _ | m
      · simp [hb]
      · have := h1 m (by omega); rwa [show n + 1 + m = n + (m + 1) by omega] at this

theorem sound_aux
    (a : Nat → Nat) (b : Nat → Int)
    (a_rec : ∀ n, a (n + 1) = (3 * a n) / 2)
    (b_rec : ∀ n, b (n + 1) = if a n % 2 = 0 then b n + 2 else b n - 1) :
    ∀ k n x c p, a n = x → AntihydraRun.run k x c = some p → b n = (c : Int) →
      (∀ m, m ≤ k → b (n + m) ≥ 0) ∧ a (n + k) = p.1 ∧ b (n + k) = (p.2 : Int) := by
  intro k n x c p hx h hb
  subst hx
  exact sound_aux' a b a_rec b_rec k n c p h hb

/-- `k` steps of `a ↦ a + ⌊a/2⌋`, with the number of odd values met. -/
def chO : Nat → Nat → Nat × Nat
  | 0, a => (a, 0)
  | k + 1, a => ((chO k (a + a / 2)).1, (chO k (a + a / 2)).2 + a % 2)

theorem chO_odd_le (k a : Nat) : (chO k a).2 ≤ k := by
  induction k generalizing a with
  | zero => simp [chO]
  | succ k ih => simp only [chO]; have := ih (a + a / 2); omega

theorem run_chO (k a c : Nat) (h : k ≤ c) :
    run k a c = some ((chO k a).1, c + 2 * k - 3 * (chO k a).2) := by
  induction k generalizing a c with
  | zero => simp [run, chO]
  | succ k ih =>
    have e : 3 * a / 2 = a + a / 2 := by omega
    have hle := chO_odd_le k (a + a / 2)
    simp only [run, chO]
    split
    · rename_i hev
      rw [e, ih (a + a / 2) (c + 2) (by omega)]
      simp only [Option.some.injEq, Prod.mk.injEq]
      refine ⟨trivial, ?_⟩; omega
    · rename_i hodd
      rw [if_neg (show ¬ c = 0 by omega), e, ih (a + a / 2) (c - 1) (by omega)]
      simp only [Option.some.injEq, Prod.mk.injEq]
      refine ⟨trivial, ?_⟩; omega

theorem chO_split (j q r : Nat) :
    chO j (2 ^ j * q + r) = (3 ^ j * q + (chO j r).1, (chO j r).2) := by
  induction j generalizing q r with
  | zero => simp [chO]
  | succ j ih =>
    have e1 : 2 ^ (j + 1) * q = 2 * (2 ^ j * q) := by
      rw [Nat.pow_succ, Nat.mul_comm (2 ^ j) 2, Nat.mul_assoc]
    have e2 : 2 ^ j * (3 * q) = 3 * (2 ^ j * q) := Nat.mul_left_comm _ _ _
    have e3 : 3 ^ j * (3 * q) = 3 ^ (j + 1) * q := by
      rw [Nat.pow_succ, Nat.mul_assoc, Nat.mul_comm 3 q]
    have hs : 2 ^ (j + 1) * q + r + (2 ^ (j + 1) * q + r) / 2 = 2 ^ j * (3 * q) + (r + r / 2) := by
      rw [e1, e2]; omega
    have hp : (2 ^ (j + 1) * q + r) % 2 = r % 2 := by rw [e1]; omega
    simp only [chO, hs, ih, e3, hp]

theorem chO_add (j k a : Nat) :
    chO (j + k) a = ((chO k (chO j a).1).1, (chO j a).2 + (chO k (chO j a).1).2) := by
  induction j generalizing a with
  | zero => simp [chO]
  | succ j ih =>
    rw [show j + 1 + k = (j + k) + 1 by omega]
    simp only [chO, ih]
    refine Prod.ext rfl ?_
    simp only; omega

def tbl : Nat := 36248866948381375846272999364046516946703098931400220021881770583867441577191090137771352710039334092549429754931661348912326972547300239978957352510080952255041887335213287863035826585635753371955495891821987328259734295282306900331711255811496868973546714320907553440082143002535291711369060338185819587856332499826018045713082239287232178085712625336470035469700148405296158557096701143791181775756462992319742808733028164097623399590216023470104128006522687791764998747582102797500316381431136858186577400715775353703335605159314228983820449518218677053964415392440340916962940892168089301165501764363524986970069789440450741329856790050375934922511831835144398330560995449183029288991738633029381553129583672942159167586872273721606058185020495968662347870923877160119111917186139442424662890036768944204637756676272557685379215397741911686664657132966849545830712728526065058346500449317138519984350019130476368574918916467217370692618892669815670552741608486839509511156021795242536023773191636024922539335980412647949586848762346693035279421244983412045112886968531027145000306524530177096955072012092141140068543302562630457015803889792731968549078472733170154419811048635760320007652115602473575840949963592310120911964869739183346971938523622781341135385469272907665088468140301226456222478400356352

/-- The table entry for `x < 256`: final value plus `2^13` times the odd count. -/
def leaf (x : Nat) : Nat := tbl / 2 ^ (17 * x) % 2 ^ 17

theorem leaf_ok : ∀ x, x < 256 → chO 8 x = (leaf x % 2 ^ 13, leaf x / 2 ^ 13) := by
  decide +kernel

/-- Evaluate `x` to a numeral before passing it on. -/
def force {β : Type} (x : Nat) (k : Nat → β) : β :=
  Nat.rec (motive := fun _ => β) (k 0) (fun n _ => k (n + 1)) x

theorem force_eq {β : Type} (x : Nat) (k : Nat → β) : force x k = k x := by
  cases x <;> rfl

/-- Eight steps by table lookup. -/
def e8 (a : Nat) : Nat × Nat :=
  (3 ^ 8 * (a / 256) + leaf (a % 256) % 2 ^ 13, leaf (a % 256) / 2 ^ 13)

theorem e8_eq (a : Nat) : e8 a = chO 8 a := by
  have h := chO_split 8 (a / 256) (a % 256)
  rw [show 2 ^ 8 = 256 by rfl, Nat.div_add_mod] at h
  rw [h, leaf_ok _ (Nat.mod_lt _ (by decide))]
  rfl

/-- `8 * m` steps by table lookups, adding the odd count to `o`. -/
def eM : Nat → Nat → Nat → Nat × Nat
  | 0, a, o => (a, o)
  | m + 1, a, o => force (e8 a).1 (fun a' => force (o + (e8 a).2) (fun o' => eM m a' o'))

theorem eM_eq (m a o : Nat) : eM m a o = ((chO (8 * m) a).1, o + (chO (8 * m) a).2) := by
  induction m generalizing a o with
  | zero => simp [eM, chO]
  | succ m ih =>
    simp only [eM, force_eq, ih, e8_eq]
    rw [show 8 * (m + 1) = 8 + 8 * m by omega, chO_add]
    refine Prod.ext rfl ?_
    simp only; omega

/-- `K * n` steps with `K = 8 * mi`, in chunks of `K` started with counter at least `K`. -/
def fast3 (mi : Nat) : Nat → Nat → Nat → Option (Nat × Nat)
  | 0, a, c => some (a, c)
  | n + 1, a, c =>
    cond (Nat.ble (8 * mi) c)
      (force (3 ^ (8 * mi) * (a / 2 ^ (8 * mi)) + (eM mi (a % 2 ^ (8 * mi)) 0).1) (fun a' =>
        force (c + 2 * (8 * mi) - 3 * (eM mi (a % 2 ^ (8 * mi)) 0).2) (fun c' => fast3 mi n a' c')))
      none

theorem fast3_eq (mi n a c : Nat) (p : Nat × Nat) (h : fast3 mi n a c = some p) :
    run (8 * mi * n) a c = some p := by
  induction n generalizing a c with
  | zero => simpa [fast3, run] using h
  | succ n ih =>
    simp only [fast3] at h
    cases hc : Nat.ble (8 * mi) c with
    | false => rw [hc] at h; cases h
    | true =>
      rw [hc] at h
      simp only [cond, force_eq, eM_eq, Nat.zero_add] at h
      have hk : 8 * mi ≤ c := Nat.le_of_ble_eq_true hc
      rw [show 8 * mi * (n + 1) = 8 * mi + 8 * mi * n by rw [Nat.mul_succ, Nat.add_comm],
        run_add, run_chO _ _ _ hk]
      have hs := chO_split (8 * mi) (a / 2 ^ (8 * mi)) (a % 2 ^ (8 * mi))
      rw [Nat.div_add_mod] at hs
      rw [hs]
      exact ih _ _ h



/-- The counter loses at most one per step. -/
theorem buffer
    (a : Nat → Nat) (b : Nat → Int)
    (b_rec : ∀ n, b (n + 1) = if a n % 2 = 0 then b n + 2 else b n - 1) :
    ∀ N k, b (N + k) ≥ b N - k := by
  intro N k
  induction k with
  | zero => simp
  | succ k ih =>
    rw [show N + (k + 1) = (N + k) + 1 by omega, b_rec]
    split <;> omega

theorem run_first : ((AntihydraRun.run 4224 8 0).bind
    (fun p => fast3 64 3898 p.1 p.2)).map Prod.snd = some 996805 := by
  decide +kernel

theorem run_two_million : ∃ x, AntihydraRun.run 2000000 8 0 = some (x, 996805) := by
  have h := run_first
  cases h0 : AntihydraRun.run 4224 8 0 with
  | none => rw [h0] at h; cases h
  | some p =>
    rw [h0] at h
    cases h1 : fast3 64 3898 p.1 p.2 with
    | none => simp [h1] at h
    | some q =>
      simp only [Option.bind, h1, Option.map, Option.some.injEq] at h
      refine ⟨q.1, ?_⟩
      have h2 := fast3_eq 64 3898 p.1 p.2 q h1
      rw [show 2000000 = 4224 + 8 * 64 * 3898 by rfl, run_add, h0]
      simp only [Option.bind, h2]
      rw [← h]

end AntihydraNonneg2996805

theorem solution
    (a : Nat → Nat) (b : Nat → Int)
    (a_ini : a 0 = 8)
    (a_rec : ∀ n, a (n + 1) = (3 * a n) / 2)
    (b_ini : b 0 = 0)
    (b_rec : ∀ n, b (n + 1) = if a n % 2 = 0 then b n + 2 else b n - 1) :
    ∀ n, n ≤ 2996805 → b n ≥ 0 := by
  obtain ⟨x, hx⟩ := AntihydraNonneg2996805.run_two_million
  obtain ⟨h1, -, h3⟩ := AntihydraNonneg2996805.sound_aux a b a_rec b_rec 2000000 0 8 0 (x, 996805)
    a_ini hx (by simpa using b_ini)
  intro n hn
  by_cases hs : n ≤ 2000000
  · simpa using h1 n hs
  · have := AntihydraNonneg2996805.buffer a b b_rec 2000000 (n - 2000000)
    rw [show 2000000 + (n - 2000000) = n by omega] at this
    simp only [Nat.zero_add] at h3
    omega
