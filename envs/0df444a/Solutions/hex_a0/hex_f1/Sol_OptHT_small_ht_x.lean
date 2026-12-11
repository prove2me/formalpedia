-- Prove2me | solution 1 for OptHT.small_ht_x
-- status  : ACCEPTED   (prove)
-- author  : @axhoover
-- created : 2026-12-10T22:59:13.769862+00:00
-- url     : https://prove2.me/submissions/a72d3eab-eeb8-4033-a48c-34f76134f9a9

import Mathlib
import Definitions.hex_fb.hex_27.Def_OblivCircuit
import Definitions.hex_76.hex_60.Def_OblivRAM
import Definitions.hex_50.hex_15.Def_OptCompact
import Definitions.hex_35.hex_49.Def_GirvingAKS_Bitonic_Correctness
import Definitions.hex_42.hex_01.Def_OptShuffle
import Definitions.hex_fb.hex_11.Def_OblivHT2
import Definitions.hex_6e.hex_7f.Def_OblivHT
import Definitions.hex_57.hex_df.Def_OptBins
import Definitions.hex_23.hex_dd.Def_GirvingAKS_Seiferas
import Theorems.hex_03.hex_e4.Thm_OptCompact_distribution
set_option autoImplicit false
section
namespace OblivRAMLib
open OblivRAM
variable {w K N : ℕ}
theorem close_zero_eq {α : Type*} {p q : PMF α} (h : Close p q 0) : p = q := by
  ext x
  have hx := h {x}
  rw [PMF.toOuterMeasure_apply_singleton, PMF.toOuterMeasure_apply_singleton] at hx
  have : (p x).toReal = (q x).toReal := by
    have := abs_nonpos_iff.mp hx; linarith
  exact (ENNReal.toReal_eq_toReal_iff' (PMF.apply_ne_top p x) (PMF.apply_ne_top q x)).mp this
theorem close_refl {α : Type*} (p : PMF α) {ε : ℝ} (hε : 0 ≤ ε) : Close p p ε := by
  intro E; simpa using hε
theorem close_of_eq {α : Type*} {p q : PMF α} (h : p = q) {ε : ℝ} (hε : 0 ≤ ε) : Close p q ε :=
  h ▸ close_refl p hε
theorem close_mono {α : Type*} {p q : PMF α} {ε ε' : ℝ} (h : Close p q ε) (hε : ε ≤ ε') :
    Close p q ε' := fun E => (h E).trans hε
namespace Machine
theorem run_succ_halt (M : Machine w K) (O : Oracle w) (f : ℕ) (r : Regs w K) (m : Mem w)
    (h : M.step r = .halt) : M.run O (f + 1) r m = PMF.pure (some (r, m, [])) := by
  simp [Machine.run, h]
theorem run_succ_read (M : Machine w K) (O : Oracle w) (f : ℕ) (r : Regs w K) (m : Mem w)
    {a : ℕ} {nx : Word w → Regs w K} (h : M.step r = .read a nx) :
    M.run O (f + 1) r m =
      (M.run O f (nx (m a)) m).map (Option.map fun x => (x.1, x.2.1, (false, a) :: x.2.2)) := by
  rw [Machine.run, h]
theorem run_succ_write (M : Machine w K) (O : Oracle w) (f : ℕ) (r : Regs w K) (m : Mem w)
    {a : ℕ} {v : Word w} {nx : Regs w K} (h : M.step r = .write a v nx) :
    M.run O (f + 1) r m =
      (M.run O f nx (Function.update m a v)).map
        (Option.map fun x => (x.1, x.2.1, (true, a) :: x.2.2)) := by
  rw [Machine.run, h]
theorem run_succ_query (M : Machine w K) (O : Oracle w) (f : ℕ) (r : Regs w K) (m : Mem w)
    {x : Fin 3 → Word w} {nx : Word w → Regs w K} (h : M.step r = .query x nx) :
    M.run O (f + 1) r m = M.run O f (nx (O x)) m := by
  rw [Machine.run, h]
theorem run_succ_sample (M : Machine w K) (O : Oracle w) (f : ℕ) (r : Regs w K) (m : Mem w)
    {k : ℕ} {hk : 0 < k} {nx : Fin k → Regs w K} (h : M.step r = .sample k hk nx) :
    M.run O (f + 1) r m =
      haveI : Nonempty (Fin k) := ⟨⟨0, hk⟩⟩
      (PMF.uniformOfFintype (Fin k)).bind fun i => M.run O f (nx i) m := by
  rw [Machine.run, h]
theorem run_succ_skip (M : Machine w K) (O : Oracle w) (f : ℕ) (r : Regs w K) (m : Mem w)
    {hk : 0 < 1} {nx : Fin 1 → Regs w K} (h : M.step r = .sample 1 hk nx) :
    M.run O (f + 1) r m = M.run O f (nx 0) m := by
  rw [run_succ_sample M O f r m h]
  have : PMF.uniformOfFintype (Fin 1) = PMF.pure 0 := by
    ext i; fin_cases i; simp
  rw [this, PMF.pure_bind]
end Machine
theorem realRun_succ (M : Machine w K) (fuel : ℕ) (O : Oracle w) (A : Adversary w N) (T : ℕ)
    (r : Regs w K) (m : Mem w) (h : Hist w) :
    realRun M fuel O A (T + 1) r m h =
      (M.run O fuel (setIn r (A h).encode) m).bind fun
        | none => PMF.pure none
        | some (r', mem', tr) => realRun M fuel O A T r' mem' (h ++ [(r' 0, tr)]) := rfl
end OblivRAMLib
end
section
namespace OblivRAMLib
theorem uniform_map_equiv {α β : Type*} [Fintype α] [Nonempty α] [Fintype β] [Nonempty β]
    (e : α ≃ β) : (PMF.uniformOfFintype α).map e = PMF.uniformOfFintype β := by
  classical
  ext b
  rw [PMF.map_apply, PMF.uniformOfFintype_apply, tsum_fintype,
    Finset.sum_eq_single (e.symm b)]
  · simp [Fintype.card_congr e]
  · intro a _ ha
    have : b ≠ e a := fun h => ha (by rw [h]; simp)
    simp [this]
  · simp
theorem uniform_prod {α β : Type*} [Fintype α] [Nonempty α] [Fintype β] [Nonempty β] :
    PMF.uniformOfFintype (α × β) =
      (PMF.uniformOfFintype α).bind fun a => (PMF.uniformOfFintype β).map (Prod.mk a) := by
  classical
  ext ⟨a, b⟩
  rw [PMF.bind_apply, tsum_fintype, Finset.sum_eq_single a]
  · rw [PMF.map_apply, tsum_fintype, Finset.sum_eq_single b]
    · simp [Fintype.card_prod, ENNReal.mul_inv]
    · intro b' _ hb; simp [Ne.symm hb]
    · simp
  · intro a' _ ha
    rw [PMF.map_apply]
    simp [Ne.symm ha]
  · simp
theorem bind_const_eq {α β : Type*} (μ : PMF α) (G : α → PMF β) (g : PMF β)
    (h : ∀ a, G a = g) : μ.bind G = g := by
  have : G = fun _ => g := funext h
  rw [this, PMF.bind_const]
theorem uniform_fun_split {D X β : Type*} [Fintype D] [DecidableEq D] [Fintype X] [Nonempty X]
    (d : D) (F : (D → X) → PMF β) :
    (PMF.uniformOfFintype (D → X)).bind F =
      (PMF.uniformOfFintype X).bind fun x =>
        (PMF.uniformOfFintype (D → X)).bind fun O => F (Function.update O d x) := by
  classical
  let φ : X × (D → X) ≃ (D → X) × X :=
    { toFun := fun p => (Function.update p.2 d p.1, p.2 d)
      invFun := fun p => (p.1 d, Function.update p.1 d p.2)
      left_inv := by rintro ⟨x, O⟩; simp
      right_inv := by rintro ⟨O, y⟩; simp }
  have h1 : (PMF.uniformOfFintype X).bind (fun x =>
        (PMF.uniformOfFintype (D → X)).bind fun O => F (Function.update O d x)) =
      (PMF.uniformOfFintype (X × (D → X))).bind fun p => F (φ p).1 := by
    rw [uniform_prod, PMF.bind_bind]
    congr 1; funext x
    rw [PMF.bind_map]; rfl
  have h2 : (PMF.uniformOfFintype (X × (D → X))).bind (fun p => F (φ p).1) =
      (PMF.uniformOfFintype ((D → X) × X)).bind fun p => F p.1 := by
    rw [← uniform_map_equiv φ, PMF.bind_map]; rfl
  rw [h1, h2, uniform_prod, PMF.bind_bind]
  congr 1; funext O
  rw [PMF.bind_map]
  exact (bind_const_eq _ _ _ fun _ => rfl).symm
variable {D X Hst : Type*} [Fintype D] [DecidableEq D] [Fintype X] [Nonempty X]
noncomputable def realP (q : Hst → Option D) (nx : Hst → X → Hst) (O : D → X) :
    ℕ → Hst → PMF Hst
  | 0, h => PMF.pure h
  | T + 1, h => match q h with
    | some d => realP q nx O T (nx h (O d))
    | none => (PMF.uniformOfFintype X).bind fun x => realP q nx O T (nx h x)
noncomputable def idealP (nx : Hst → X → Hst) : ℕ → Hst → PMF Hst
  | 0, h => PMF.pure h
  | T + 1, h => (PMF.uniformOfFintype X).bind fun x => idealP nx T (nx h x)
theorem realP_update (q : Hst → Option D) (nx : Hst → X → Hst) (past : Hst → Set D)
    (hfresh : ∀ h d, q h = some d → d ∉ past h) (hpast : ∀ h x, past h ⊆ past (nx h x))
    (O : D → X) (d : D) (x : X) :
    ∀ T h, d ∈ past h → realP q nx (Function.update O d x) T h = realP q nx O T h := by
  intro T
  induction T with
  | zero => intro h _; rfl
  | succ T ih =>
    intro h hd
    simp only [realP]
    cases hq : q h with
    | none =>
      simp only
      congr 1; funext y; exact ih _ (hpast h y hd)
    | some d' =>
      simp only
      have hne : d' ≠ d := fun he => hfresh h d' hq (he ▸ hd)
      rw [Function.update_of_ne hne]
      exact ih _ (hpast h _ hd)
theorem adaptive_lazy (q : Hst → Option D) (nx : Hst → X → Hst) (past : Hst → Set D)
    (hfresh : ∀ h d, q h = some d → d ∉ past h) (hpast : ∀ h x, past h ⊆ past (nx h x))
    (hq : ∀ h d, q h = some d → ∀ x, d ∈ past (nx h x)) :
    ∀ T h, (PMF.uniformOfFintype (D → X)).bind (fun O => realP q nx O T h) = idealP nx T h := by
  intro T
  induction T with
  | zero => intro h; simp [realP, idealP]
  | succ T ih =>
    intro h
    cases hqh : q h with
    | none =>
      simp only [realP, idealP, hqh]
      rw [PMF.bind_comm]
      congr 1; funext x; exact ih _
    | some d =>
      simp only [realP, idealP, hqh]
      rw [uniform_fun_split d]
      congr 1; funext x
      simp only [Function.update_self]
      rw [← ih (nx h x)]
      congr 1; funext O
      exact realP_update q nx past hfresh hpast O d x T _ (hq h d hqh x)
end OblivRAMLib
end
section
namespace OblivRAMLib
open OblivRAM
variable {w K : ℕ}
inductive DetExec (M : Machine w K) (O : Oracle w) :
    Regs w K → Mem w → Regs w K → Mem w → Trace → ℕ → Prop
  | refl (r : Regs w K) (m : Mem w) : DetExec M O r m r m [] 0
  | read {r : Regs w K} {m : Mem w} {a : ℕ} {nx : Word w → Regs w K} {r' : Regs w K}
      {m' : Mem w} {t : Trace} {k : ℕ} :
      M.step r = .read a nx → DetExec M O (nx (m a)) m r' m' t k →
        DetExec M O r m r' m' ((false, a) :: t) (k + 1)
  | write {r : Regs w K} {m : Mem w} {a : ℕ} {v : Word w} {nx : Regs w K} {r' : Regs w K}
      {m' : Mem w} {t : Trace} {k : ℕ} :
      M.step r = .write a v nx → DetExec M O nx (Function.update m a v) r' m' t k →
        DetExec M O r m r' m' ((true, a) :: t) (k + 1)
  | skip {r : Regs w K} {m : Mem w} {hk : 0 < 1} {nx : Fin 1 → Regs w K} {r' : Regs w K}
      {m' : Mem w} {t : Trace} {k : ℕ} :
      M.step r = .sample 1 hk nx → DetExec M O (nx 0) m r' m' t k → DetExec M O r m r' m' t (k + 1)
  | query {r : Regs w K} {m : Mem w} {x : Fin 3 → Word w} {nx : Word w → Regs w K}
      {r' : Regs w K} {m' : Mem w} {t : Trace} {k : ℕ} :
      M.step r = .query x nx → DetExec M O (nx (O x)) m r' m' t k → DetExec M O r m r' m' t (k + 1)
namespace DetExec
variable {M : Machine w K} {O : Oracle w}
theorem cast {r m r' m' t k t' k'} (h : DetExec M O r m r' m' t k) (ht : t = t') (hk : k = k') :
    DetExec M O r m r' m' t' k' := ht ▸ hk ▸ h
theorem trans {r m r1 m1 t1 k1 r2 m2 t2 k2}
    (h1 : DetExec M O r m r1 m1 t1 k1) (h2 : DetExec M O r1 m1 r2 m2 t2 k2) :
    DetExec M O r m r2 m2 (t1 ++ t2) (k1 + k2) := by
  induction h1 with
  | refl => simpa using h2
  | read hs _ ih => exact (DetExec.read hs (ih h2)).cast (by simp) (by omega)
  | write hs _ ih => exact (DetExec.write hs (ih h2)).cast (by simp) (by omega)
  | skip hs _ ih => exact (DetExec.skip hs (ih h2)).cast (by simp) (by omega)
  | query hs _ ih => exact (DetExec.query hs (ih h2)).cast (by simp) (by omega)
theorem run_eq {r m r' m' t k} (h : DetExec M O r m r' m' t k) (hh : M.step r' = .halt) :
    ∀ f, k < f → M.run O f r m = PMF.pure (some (r', m', t)) := by
  induction h with
  | refl r m =>
    intro f hf
    obtain ⟨g, rfl⟩ : ∃ g, f = g + 1 := ⟨f - 1, by omega⟩
    exact Machine.run_succ_halt M O g _ _ hh
  | read hs _ ih =>
    intro f hf
    obtain ⟨g, rfl⟩ : ∃ g, f = g + 1 := ⟨f - 1, by omega⟩
    rw [Machine.run_succ_read M O g _ _ hs, ih hh g (by omega), PMF.pure_map]; rfl
  | write hs _ ih =>
    intro f hf
    obtain ⟨g, rfl⟩ : ∃ g, f = g + 1 := ⟨f - 1, by omega⟩
    rw [Machine.run_succ_write M O g _ _ hs, ih hh g (by omega), PMF.pure_map]; rfl
  | skip hs _ ih =>
    intro f hf
    obtain ⟨g, rfl⟩ : ∃ g, f = g + 1 := ⟨f - 1, by omega⟩
    rw [Machine.run_succ_skip M O g _ _ hs, ih hh g (by omega)]
  | query hs _ ih =>
    intro f hf
    obtain ⟨g, rfl⟩ : ∃ g, f = g + 1 := ⟨f - 1, by omega⟩
    rw [Machine.run_succ_query M O g _ _ hs, ih hh g (by omega)]
theorem iter (s : ℕ → Regs w K) (mm : ℕ → Mem w) (τ : ℕ → Trace) (c : ℕ) :
    ∀ n, (∀ j < n, DetExec M O (s j) (mm j) (s (j + 1)) (mm (j + 1)) (τ j) c) →
      DetExec M O (s 0) (mm 0) (s n) (mm n) ((List.range n).flatMap τ) (n * c) := by
  intro n
  induction n with
  | zero => intro _; simpa using DetExec.refl (M := M) (O := O) (s 0) (mm 0)
  | succ n ih =>
    intro h
    have := (ih fun j hj => h j (by omega)).trans (h n (by omega))
    refine this.cast ?_ ?_
    · simp [List.range_succ, List.flatMap_append]
    · ring
end DetExec
end OblivRAMLib
end
section
namespace PerfORAM
open OblivRAM OblivRAMLib
variable {w K : ℕ}
def prependOut (t : Trace) : Option (Regs w K × Mem w × Trace) → Option (Regs w K × Mem w × Trace) :=
  Option.map fun x => (x.1, x.2.1, t ++ x.2.2)
theorem prependOut_nil : (prependOut (w := w) (K := K) []) = id := by
  funext x; cases x <;> simp [prependOut]
theorem prependOut_append (t1 t2 : Trace) :
    (prependOut (w := w) (K := K) t1) ∘ prependOut t2 = prependOut (t1 ++ t2) := by
  funext x; cases x <;> simp [prependOut]
theorem _root_.OblivRAMLib.DetExec.run_prefix {M : Machine w K} {O : Oracle w} {r m r' m' t k}
    (h : DetExec M O r m r' m' t k) :
    ∀ f, M.run O (k + f) r m = (M.run O f r' m').map (prependOut t) := by
  induction h with
  | refl r m => intro f; simp [prependOut_nil, PMF.map_id]
  | @read r m a nx r' m' t k hs _ ih =>
    intro f
    rw [show k + 1 + f = (k + f) + 1 by omega, Machine.run_succ_read M O _ _ _ hs, ih f, PMF.map_comp]
    congr 1; funext x; cases x <;> simp [prependOut]
  | @write r m a v nx r' m' t k hs _ ih =>
    intro f
    rw [show k + 1 + f = (k + f) + 1 by omega, Machine.run_succ_write M O _ _ _ hs, ih f, PMF.map_comp]
    congr 1; funext x; cases x <;> simp [prependOut]
  | @skip r m hk nx r' m' t k hs _ ih =>
    intro f
    rw [show k + 1 + f = (k + f) + 1 by omega, Machine.run_succ_skip M O _ _ _ hs, ih f]
  | @query r m x nx r' m' t k hs _ ih =>
    intro f
    rw [show k + 1 + f = (k + f) + 1 by omega, Machine.run_succ_query M O _ _ _ hs, ih f]
end PerfORAM
end
section
set_option autoImplicit false
namespace SmallX.EmbedR960
open OblivRAM OblivRAMLib PerfORAM
variable {w : ℕ}
abbrev Circ (w : ℕ) := OblivCircuit.Circuit (Word w)
abbrev G (w : ℕ) := OblivCircuit.Gate (Word w)
abbrev Rg (w : ℕ) := Regs w 960
def iR : Fin (960 + 3) := 959
def iGh : Fin (960 + 3) := 960
def iJ : Fin (960 + 3) := 961
def iG : Fin (960 + 3) := 962
def idx (r : Rg w) : ℕ := (r iGh).val * 2 ^ w + (r iG).val
def vReg (j : ℕ) : Fin (960 + 3) := ⟨(3 + j) % 963, Nat.mod_lt _ (by norm_num)⟩
def vals (r : Rg w) (k : ℕ) : Fin k → Word w := fun i => r (vReg i)
def gateAt (c : Circ w) (i : ℕ) : Option (G w) := (c.drop i).head?
def Scratch (i : Fin (960 + 3)) : Prop := (3 ≤ i.val ∧ i.val < 515) ∨ i = iR ∨ i = iJ
instance instFlatX1 : DecidablePred (Scratch) := fun i => by unfold Scratch; infer_instance
def KeptR (i : Fin (960 + 3)) : Prop := ¬ Scratch i ∧ i ≠ iG ∧ i ≠ iGh
def setIdx (r : Rg w) (n : ℕ) : Rg w :=
  Function.update (Function.update r iG (Word.ofNat w (n % 2 ^ w))) iGh (Word.ofNat w (n / 2 ^ w))
def advance (r : Rg w) : Rg w := fun i =>
  if Scratch i then Word.zero w else setIdx r (idx r + 1) i
instance instFlatX2 (g : G w) : NeZero g.m := ⟨g.m_pos.ne'⟩
def rhoOf (g : G w) (r : Rg w) : Fin g.m :=
  if h : (r iR).val < g.m then ⟨_, h⟩ else ⟨0, g.m_pos⟩
def embedStep (c : Circ w) (r : Rg w) : Op w 960 :=
  match gateAt c (idx r) with
  | none => .halt
  | some g =>
    if hj : (r iJ).val < g.k then
      .read (g.addr ⟨(r iJ).val, hj⟩)
        (fun v => Function.update (Function.update r (vReg (r iJ).val) v) iJ
          (Word.ofNat w ((r iJ).val + 1)))
    else if hk : (r iJ).val = g.k then
      .sample g.m g.m_pos (fun ρ => Function.update (Function.update r iR (Word.ofNat w ρ.val)) iJ
          (Word.ofNat w (g.k + 1)))
    else if hj2 : (r iJ).val < 2 * g.k + 1 then
      .write (g.addr ⟨(r iJ).val - g.k - 1, by omega⟩)
        (g.f (vals r g.k) (rhoOf g r) ⟨(r iJ).val - g.k - 1, by omega⟩)
        (Function.update r iJ (Word.ofNat w ((r iJ).val + 1)))
    else .sample 1 Nat.one_pos (fun _ => advance r)
def addrN (g : G w) (i : ℕ) : ℕ := if h : i < g.k then g.addr ⟨i, h⟩ else 0
def gateTrace (g : G w) : Trace :=
  (List.range g.k).map (fun i => (false, addrN g i)) ++ (List.range g.k).map (fun i => (true, addrN g i))
def circTrace (c : Circ w) : Trace := c.flatMap gateTrace
theorem circTrace_length (c : Circ w) : (circTrace c).length = 2 * OblivCircuit.Circuit.cost c := by
  induction c with
  | nil => simp [circTrace, OblivCircuit.Circuit.cost]
  | cons g c ih =>
    simp only [circTrace, List.flatMap_cons, List.length_append] at ih ⊢
    rw [ih]; simp [gateTrace, OblivCircuit.Circuit.cost]; ring
theorem ofNat_val {a : ℕ} (h : a < 2 ^ w) : (Word.ofNat w a).val = a := Nat.mod_eq_of_lt h
theorem vReg_val {j : ℕ} (hj : j < 960) : (vReg j).val = 3 + j := by
  simp [vReg, Nat.mod_eq_of_lt (show 3 + j < 963 by omega)]
theorem vReg_scratch {j : ℕ} (hj : j < 512) : Scratch (vReg j) := by
  left; rw [vReg_val (by omega)]; omega
theorem vReg_ne_J {j : ℕ} (hj : j < 512) : vReg j ≠ iJ := by
  intro h; have := congrArg Fin.val h; rw [vReg_val (by omega)] at this; simp [iJ] at this; omega
theorem vReg_ne_R {j : ℕ} (hj : j < 512) : vReg j ≠ iR := by
  intro h; have := congrArg Fin.val h; rw [vReg_val (by omega)] at this; simp [iR] at this; omega
theorem vReg_ne_G {j : ℕ} (hj : j < 512) : vReg j ≠ iG := by
  intro h; have := congrArg Fin.val h; rw [vReg_val (by omega)] at this; simp [iG] at this; omega
theorem vReg_ne_Gh {j : ℕ} (hj : j < 512) : vReg j ≠ iGh := by
  intro h; have := congrArg Fin.val h; rw [vReg_val (by omega)] at this; simp [iGh] at this; omega
theorem vReg_inj {i j : ℕ} (hi : i < 512) (hj : j < 512) (h : vReg i = vReg j) : i = j := by
  have := congrArg Fin.val h; rw [vReg_val (by omega), vReg_val (by omega)] at this; omega
theorem kept_ne_scratch {i j : Fin (960 + 3)} (hi : KeptR i) (hj : Scratch j) : i ≠ j := by
  rintro rfl; exact hi.1 hj
theorem idx_upd (r : Rg w) (i : Fin (960 + 3)) (v : Word w) (h1 : i ≠ iG) (h2 : i ≠ iGh) :
    idx (Function.update r i v) = idx r := by
  unfold idx; rw [Function.update_of_ne (Ne.symm h1), Function.update_of_ne (Ne.symm h2)]
theorem scratch_ne_G {i : Fin (960 + 3)} (h : Scratch i) : i ≠ iG := by
  rcases h with h | rfl | rfl
  · intro e; subst e; simp [iG] at h
  · decide
  · decide
theorem scratch_ne_Gh {i : Fin (960 + 3)} (h : Scratch i) : i ≠ iGh := by
  rcases h with h | rfl | rfl
  · intro e; subst e; simp [iGh] at h
  · decide
  · decide
theorem idx_setIdx (r : Rg w) (n : ℕ) (hn : n < 2 ^ w * 2 ^ w) : idx (setIdx r n) = n := by
  unfold idx setIdx
  rw [Function.update_self, Function.update_of_ne (by decide : iG ≠ iGh), Function.update_self]
  rw [ofNat_val (Nat.mod_lt _ (Nat.two_pow_pos w)), ofNat_val (Nat.div_lt_of_lt_mul hn)]
  exact Nat.div_add_mod' n (2 ^ w)
theorem setIdx_idx (r : Rg w) : setIdx r (idx r) = r := by
  have hlt : (r iG).val < 2 ^ w := (r iG).isLt
  have h1 : idx r % 2 ^ w = (r iG).val := by unfold idx; rw [Nat.mul_comm, Nat.mul_add_mod]; exact Nat.mod_eq_of_lt hlt
  have h2 : idx r / 2 ^ w = (r iGh).val := by
    unfold idx; rw [Nat.mul_comm, Nat.mul_add_div (Nat.two_pow_pos w), Nat.div_eq_of_lt hlt, add_zero]
  funext i
  unfold setIdx
  by_cases hi : i = iGh
  · subst hi; rw [Function.update_self, h2]; exact Fin.ext (ofNat_val (r iGh).isLt)
  · rw [Function.update_of_ne hi]
    by_cases hi' : i = iG
    · subst hi'; rw [Function.update_self, h1]; exact Fin.ext (ofNat_val hlt)
    · rw [Function.update_of_ne hi']
theorem setIdx_setIdx (r : Rg w) (a b : ℕ) : setIdx (setIdx r a) b = setIdx r b := by
  funext i; unfold setIdx
  by_cases hi : i = iGh
  · subst hi; simp
  · by_cases hi' : i = iG
    · subst hi'; simp [Function.update_of_ne (by decide : iG ≠ iGh)]
    · simp [Function.update_of_ne hi, Function.update_of_ne hi']
theorem setIdx_kept (r : Rg w) (n : ℕ) (i : Fin (960 + 3)) (h1 : i ≠ iG) (h2 : i ≠ iGh) :
    setIdx r n i = r i := by
  unfold setIdx; rw [Function.update_of_ne h2, Function.update_of_ne h1]
def Clean (r : Rg w) : Prop := ∀ i, Scratch i → r i = Word.zero w
noncomputable def memW (g : G w) (mem : Mem w) (ρ : Fin g.m) : ℕ → Mem w
  | 0 => mem
  | j + 1 => if h : j < g.k then
      Function.update (memW g mem ρ j) (g.addr ⟨j, h⟩) (g.f (fun i => mem (g.addr i)) ρ ⟨j, h⟩)
    else memW g mem ρ j
theorem memW_apply (g : G w) (mem : Mem w) (ρ : Fin g.m) :
    ∀ j ≤ g.k, ∀ a, memW g mem ρ j a =
      if h : ∃ i : Fin g.k, (i : ℕ) < j ∧ g.addr i = a then
        g.f (fun i => mem (g.addr i)) ρ (Classical.choose h) else mem a := by
  intro j
  induction j with
  | zero => intro _ a; simp [memW]
  | succ j ih =>
    intro hj a
    simp only [memW, dif_pos (show j < g.k by omega)]
    by_cases ha : g.addr ⟨j, by omega⟩ = a
    · subst ha
      rw [Function.update_self]
      have hex : ∃ i : Fin g.k, (i : ℕ) < j + 1 ∧ g.addr i = g.addr ⟨j, by omega⟩ :=
        ⟨⟨j, by omega⟩, by simp, rfl⟩
      rw [dif_pos hex]
      have := (Classical.choose_spec hex).2
      rw [g.addr_inj this]
    · rw [Function.update_of_ne (Ne.symm ha), ih (by omega) a]
      have hiff : (∃ i : Fin g.k, (i : ℕ) < j ∧ g.addr i = a) ↔
          (∃ i : Fin g.k, (i : ℕ) < j + 1 ∧ g.addr i = a) := by
        constructor
        · rintro ⟨i, hi, h⟩; exact ⟨i, by omega, h⟩
        · rintro ⟨i, hi, h⟩
          refine ⟨i, ?_, h⟩
          rcases Nat.lt_succ_iff_lt_or_eq.mp hi with hi | hi
          · exact hi
          · exfalso; apply ha; rw [← h]; congr 1; exact Fin.ext hi.symm
      by_cases hex : ∃ i : Fin g.k, (i : ℕ) < j ∧ g.addr i = a
      · rw [dif_pos hex, dif_pos (hiff.mp hex)]
        congr 1
        exact g.addr_inj ((Classical.choose_spec hex).2.trans (Classical.choose_spec (hiff.mp hex)).2.symm)
      · rw [dif_neg hex, dif_neg (fun h => hex (hiff.mpr h))]
theorem memW_full (g : G w) (mem : Mem w) (ρ : Fin g.m) : memW g mem ρ g.k = g.apply mem ρ := by
  funext a
  rw [memW_apply g mem ρ g.k le_rfl a]
  unfold OblivCircuit.Gate.apply
  have hiff : (∃ i : Fin g.k, (i : ℕ) < g.k ∧ g.addr i = a) ↔ (∃ i, g.addr i = a) :=
    ⟨fun ⟨i, _, h⟩ => ⟨i, h⟩, fun ⟨i, h⟩ => ⟨i, i.isLt, h⟩⟩
  by_cases hex : ∃ i, g.addr i = a
  · rw [dif_pos (hiff.mpr hex), dif_pos hex]
    congr 1
    exact g.addr_inj ((Classical.choose_spec (hiff.mpr hex)).2.trans (Classical.choose_spec hex).symm)
  · rw [dif_neg (fun h => hex (hiff.mp h)), dif_neg hex]
section run
variable (c : Circ w) (M : Machine w 960) (O : Oracle w) (Q : Rg w → Prop)
  (hQ : ∀ r r' : Rg w, (∀ i, KeptR i → r' i = r i) → Q r → Q r')
  (hM : ∀ r, Q r → gateAt c (idx r) ≠ none → M.step r = embedStep c r)
include hQ hM in
theorem gate_run (g : G w) (gi : ℕ) (hg : gateAt c gi = some g) (hk : g.k ≤ 512)
    (hm : g.m ≤ 2 ^ w) (h2k : 2 * g.k + 2 < 2 ^ w) (_hgi : gi + 1 < 2 ^ w * 2 ^ w)
    (r : Rg w) (mem : Mem w) (hQr : Q r) (hC : Clean r) (hG : idx r = gi) :
    ∀ f, M.run O (2 * g.k + 2 + f) r mem =
      (PMF.uniformOfFintype (Fin g.m)).bind fun ρ =>
        (M.run O f (setIdx r (gi + 1)) (g.apply mem ρ)).map (prependOut (gateTrace g)) := by
  have hJGh : iJ ≠ iGh := by decide
  have hJG : iJ ≠ iG := by decide
  have hRG : iR ≠ iG := by decide
  have hRGh : iR ≠ iGh := by decide
  have hRJ : iR ≠ iJ := by decide
  have hgn : gateAt c gi ≠ none := by rw [hg]; simp
  have hJ0 : (r iJ).val = 0 := by rw [hC iJ (Or.inr (Or.inr rfl))]; rfl
  have hread : ∀ j ≤ g.k, ∃ rj, DetExec M O r mem rj mem
      ((List.range j).map (fun i => (false, addrN g i))) j ∧ idx rj = gi ∧ (rj iJ).val = j ∧
      (∀ i < j, rj (vReg i) = mem (addrN g i)) ∧ (∀ i, i ≠ iJ → (∀ i' < j, i ≠ vReg i') → rj i = r i) := by
    intro j
    induction j with
    | zero => intro _; exact ⟨r, by simpa using DetExec.refl _ _, hG, hJ0, fun i hi => by omega,
        fun _ _ _ => rfl⟩
    | succ j ih =>
      intro hj
      obtain ⟨rj, hex, hG', hJ', hV, hKp⟩ := ih (by omega)
      have hQj : Q rj := hQ r rj (fun i hi => hKp i (kept_ne_scratch hi (Or.inr (Or.inr rfl)))
        (fun i' hi' => kept_ne_scratch hi (vReg_scratch (by omega)))) hQr
      have hs : M.step rj = .read (g.addr ⟨j, by omega⟩)
          (fun v => Function.update (Function.update rj (vReg j) v) iJ (Word.ofNat w (j + 1))) := by
        rw [hM rj hQj (by rw [hG']; exact hgn)]
        have hj' : (rj iJ).val < g.k := by omega
        simp only [embedStep, hG', hg, dif_pos hj']
        simp only [hJ']
      refine ⟨_, (hex.trans (DetExec.read hs (DetExec.refl _ _))).cast ?_ rfl, ?_, ?_, ?_, ?_⟩
      · simp [List.range_succ, addrN, show j < g.k by omega]
      · rw [idx_upd _ _ _ hJG hJGh, idx_upd _ _ _ (vReg_ne_G (by omega)) (vReg_ne_Gh (by omega)), hG']
      · rw [Function.update_self]; exact ofNat_val (by omega)
      · intro i hi
        rw [Function.update_of_ne (vReg_ne_J (by omega))]
        by_cases hij : i = j
        · subst hij; rw [Function.update_self]; simp [addrN, show i < g.k by omega]
        · rw [Function.update_of_ne, hV i (by omega)]
          intro h; exact hij (vReg_inj (by omega) (by omega) h)
      · intro i hi1 hi2
        rw [Function.update_of_ne hi1, Function.update_of_ne (hi2 j (by omega)),
          hKp i hi1 (fun i' hi' => hi2 i' (by omega))]
  obtain ⟨rk, hexk, hGk, hJk, hVk, hKk⟩ := hread g.k le_rfl
  have hQk : Q rk := hQ r rk (fun i hi => hKk i (kept_ne_scratch hi (Or.inr (Or.inr rfl)))
    (fun i' hi' => kept_ne_scratch hi (vReg_scratch (by omega)))) hQr
  have hsamp : M.step rk = .sample g.m g.m_pos (fun ρ => Function.update (Function.update rk iR
      (Word.ofNat w ρ.val)) iJ (Word.ofNat w (g.k + 1))) := by
    rw [hM rk hQk (by rw [hGk]; exact hgn)]
    simp only [embedStep, hGk, hg, dif_neg (show ¬ (rk iJ).val < g.k by omega), dif_pos hJk]
  intro f
  rw [show 2 * g.k + 2 + f = g.k + ((g.k + 1 + f) + 1) by omega, hexk.run_prefix,
    Machine.run_succ_sample M O _ _ _ hsamp, PMF.map_bind]
  congr 1; funext ρ
  set r0 := Function.update (Function.update rk iR (Word.ofNat w ρ.val)) iJ (Word.ofNat w (g.k + 1))
    with hr0
  have hrho : rhoOf g r0 = ρ := by
    unfold rhoOf
    have : (r0 iR).val = ρ.val := by
      rw [hr0, Function.update_of_ne hRJ, Function.update_self]; exact ofNat_val (lt_of_lt_of_le ρ.isLt hm)
    rw [dif_pos (by rw [this]; exact ρ.isLt)]; exact Fin.ext this
  have hwrite : ∀ j ≤ g.k, ∃ r', DetExec M O r0 mem r' (memW g mem ρ j)
      ((List.range j).map (fun i => (true, addrN g i))) j ∧ idx r' = gi ∧
      (r' iJ).val = g.k + 1 + j ∧ ∀ i, i ≠ iJ → r' i = r0 i := by
    intro j
    induction j with
    | zero => intro _; refine ⟨r0, by simpa [memW] using DetExec.refl _ _, ?_, ?_, fun _ _ => rfl⟩
              · rw [hr0, idx_upd _ _ _ hJG hJGh, idx_upd _ _ _ hRG hRGh, hGk]
              · rw [hr0, Function.update_self]; exact ofNat_val (by omega)
    | succ j ih =>
      intro hj
      obtain ⟨rj, hex, hG', hJ', hV⟩ := ih (by omega)
      have hQj : Q rj := hQ r rj (fun i hi => by
        rw [hV i (kept_ne_scratch hi (Or.inr (Or.inr rfl))), hr0,
          Function.update_of_ne (kept_ne_scratch hi (Or.inr (Or.inr rfl))),
          Function.update_of_ne (kept_ne_scratch hi (Or.inr (Or.inl rfl))),
          hKk i (kept_ne_scratch hi (Or.inr (Or.inr rfl)))
            (fun i' hi' => kept_ne_scratch hi (vReg_scratch (by omega)))]) hQr
      have hvals : vals rj g.k = fun i => mem (g.addr i) := by
        funext i; simp only [vals]
        rw [hV _ (vReg_ne_J (by omega)), hr0, Function.update_of_ne (vReg_ne_J (by omega)),
          Function.update_of_ne (vReg_ne_R (by omega)), hVk i i.isLt]; simp [addrN]
      have hrj : rhoOf g rj = ρ := by
        rw [← hrho]; unfold rhoOf; rw [hV iR hRJ]
      have hs : M.step rj = .write (g.addr ⟨j, by omega⟩) (g.f (fun i => mem (g.addr i)) ρ ⟨j, by omega⟩)
          (Function.update rj iJ (Word.ofNat w (g.k + 1 + j + 1))) := by
        rw [hM rj hQj (by rw [hG']; exact hgn)]
        have hfin : (⟨(rj iJ).val - g.k - 1, by omega⟩ : Fin g.k) = ⟨j, by omega⟩ := Fin.ext (by simp; omega)
        simp only [embedStep, hG', hg, dif_neg (show ¬ (rj iJ).val < g.k by omega),
          dif_neg (show ¬ (rj iJ).val = g.k by omega), dif_pos (show (rj iJ).val < 2 * g.k + 1 by omega)]
        rw [hfin, hvals, hrj, hJ']
      have hm' : memW g mem ρ (j + 1) = Function.update (memW g mem ρ j) (g.addr ⟨j, by omega⟩)
          (g.f (fun i => mem (g.addr i)) ρ ⟨j, by omega⟩) := by
        simp [memW, show j < g.k by omega]
      rw [hm']
      refine ⟨_, (hex.trans (DetExec.write hs (DetExec.refl _ _))).cast ?_ (by omega), ?_, ?_, ?_⟩
      · simp [List.range_succ, addrN, show j < g.k by omega]
      · rw [idx_upd _ _ _ hJG hJGh, hG']
      · rw [Function.update_self]; exact ofNat_val (by omega)
      · intro i hi; rw [Function.update_of_ne hi, hV i hi]
  obtain ⟨rw', hexw, hGw, hJw, hKw⟩ := hwrite g.k le_rfl
  have hQw : Q rw' := hQ r rw' (fun i hi => by
    rw [hKw i (kept_ne_scratch hi (Or.inr (Or.inr rfl))), hr0,
      Function.update_of_ne (kept_ne_scratch hi (Or.inr (Or.inr rfl))),
      Function.update_of_ne (kept_ne_scratch hi (Or.inr (Or.inl rfl))),
      hKk i (kept_ne_scratch hi (Or.inr (Or.inr rfl)))
        (fun i' hi' => kept_ne_scratch hi (vReg_scratch (by omega)))]) hQr
  have hskip : M.step rw' = .sample 1 Nat.one_pos (fun _ => advance rw') := by
    rw [hM rw' hQw (by rw [hGw]; exact hgn)]
    simp only [embedStep, hGw, hg, dif_neg (show ¬ (rw' iJ).val < g.k by omega),
      dif_neg (show ¬ (rw' iJ).val = g.k by omega), dif_neg (show ¬ (rw' iJ).val < 2 * g.k + 1 by omega)]
  have hadv : advance rw' = setIdx r (gi + 1) := by
    funext i
    unfold advance
    by_cases hs : Scratch i
    · rw [if_pos hs, setIdx_kept _ _ _ (scratch_ne_G hs) (scratch_ne_Gh hs), hC i hs]
    · rw [if_neg hs, hGw]
      by_cases h1 : i = iG
      · subst h1; unfold setIdx; rw [Function.update_of_ne (by decide), Function.update_self,
          Function.update_of_ne (by decide), Function.update_self]
      · by_cases h2 : i = iGh
        · subst h2; unfold setIdx; rw [Function.update_self, Function.update_self]
        · rw [setIdx_kept _ _ _ h1 h2, setIdx_kept _ _ _ h1 h2, hKw i (fun e => hs (Or.inr (Or.inr e))),
            hr0, Function.update_of_ne (fun e => hs (Or.inr (Or.inr e))),
            Function.update_of_ne (fun e => hs (Or.inr (Or.inl e))),
            hKk i (fun e => hs (Or.inr (Or.inr e))) (fun i' hi' e => hs (e ▸ vReg_scratch (by omega)))]
  rw [show g.k + 1 + f = g.k + (f + 1) by omega, hexw.run_prefix, Machine.run_succ_skip M O _ _ _ hskip, hadv, memW_full, PMF.map_comp,
    prependOut_append]
  rfl
instance tapeNonempty : (d : Circ w) → Nonempty (OblivCircuit.Circuit.Tape d)
  | [] => ⟨PUnit.unit⟩
  | g :: d => ⟨(⟨0, g.m_pos⟩, (tapeNonempty d).some)⟩
include hQ hM in
theorem circuit_run (hlen : c.length < 2 ^ w * 2 ^ w) (hk : OblivCircuit.Circuit.MaxArity c 512)
    (hm : OblivCircuit.Circuit.MaxSample c (2 ^ w)) (h2k : ∀ g ∈ c, 2 * g.k + 2 < 2 ^ w) :
    ∀ n gi (r : Rg w) (mem : Mem w) (d : Circ w), gi + n = c.length → c.drop gi = d →
      Q r → Clean r → idx r = gi → ∀ f,
      M.run O (2 * OblivCircuit.Circuit.cost d + 2 * d.length + f) r mem =
        (PMF.uniformOfFintype (OblivCircuit.Circuit.Tape d)).bind fun t =>
          (M.run O f (setIdx r c.length) (OblivCircuit.Circuit.run d t mem)).map
            (prependOut (circTrace d)) := by
  intro n
  induction n with
  | zero =>
    intro gi r mem d hn hd hQr hC hG f
    have : d = [] := by rw [← hd]; simp; omega
    subst this
    have hr : setIdx r c.length = r := by rw [← hn, add_zero, ← hG, setIdx_idx]
    simp only [OblivCircuit.Circuit.cost, List.map_nil, List.sum_nil, List.length_nil, mul_zero,
      zero_add, hr, circTrace, List.flatMap_nil, prependOut_nil, PMF.map_id]
    exact (PMF.bind_const _ _).symm
  | succ n ih =>
    intro gi r mem d hn hd hQr hC hG f
    obtain ⟨g, d', rfl⟩ : ∃ g d', d = g :: d' := by
      cases d with
      | nil => exfalso; have := congrArg List.length hd; simp at this; omega
      | cons g d' => exact ⟨g, d', rfl⟩
    have hgmem : g ∈ c := List.mem_of_mem_drop (by rw [hd]; simp)
    have hg : gateAt c gi = some g := by simp [gateAt, hd]
    have hd' : c.drop (gi + 1) = d' := by rw [← List.drop_drop, hd]; rfl
    have hcost : 2 * OblivCircuit.Circuit.cost (g :: d') + 2 * (g :: d').length + f =
        2 * g.k + 2 + (2 * OblivCircuit.Circuit.cost d' + 2 * d'.length + f) := by
      simp [OblivCircuit.Circuit.cost]; ring
    rw [hcost, gate_run c M O Q hQ hM g gi hg (hk g hgmem) (hm g hgmem) (h2k g hgmem) (by omega)
      r mem hQr hC hG]
    have hQ' : Q (setIdx r (gi + 1)) := hQ r _ (fun i hi => setIdx_kept _ _ _ hi.2.1 hi.2.2) hQr
    have hC' : Clean (setIdx r (gi + 1)) := fun i hi => by
      rw [setIdx_kept _ _ _ (scratch_ne_G hi) (scratch_ne_Gh hi)]; exact hC i hi
    have hG' : idx (setIdx r (gi + 1)) = gi + 1 := idx_setIdx _ _ (by omega)
    simp_rw [ih (gi + 1) _ _ d' (by omega) hd' hQ' hC' hG' f, setIdx_setIdx]
    have hu : ∀ {β : Type} (F : Fin g.m × OblivCircuit.Circuit.Tape d' → PMF β),
        (PMF.uniformOfFintype (Fin g.m × OblivCircuit.Circuit.Tape d')).bind F =
          (PMF.uniformOfFintype (Fin g.m)).bind fun ρ =>
            (PMF.uniformOfFintype (OblivCircuit.Circuit.Tape d')).bind fun t => F (ρ, t) := by
      intro β F
      rw [uniform_prod, PMF.bind_bind]
      congr 1; funext ρ; rw [PMF.bind_map]; rfl
    rw [eq_comm]
    refine (hu (fun t => PMF.map (prependOut (circTrace (g :: d')))
      (M.run O f (setIdx r c.length) (OblivCircuit.Circuit.run (g :: d') t mem)))).trans ?_
    congr 1; funext ρ
    rw [PMF.map_bind]
    congr 1; funext t
    rw [PMF.map_comp, prependOut_append]
    rfl
end run
end SmallX.EmbedR960
end
section
namespace OptCompactLib
open OblivCircuit
section Basic
variable {W : Type}
noncomputable def runD : Circuit W → (ℕ → W) → (ℕ → W)
  | [], mem => mem
  | g :: c, mem => runD c (g.apply mem ⟨0, g.m_pos⟩)
theorem run_eq_runD : ∀ (c : Circuit W), c.Deterministic → ∀ t mem,
    c.run t mem = runD c mem
  | [], _, _, _ => rfl
  | g :: c, h, t, mem => by
    have hg : g.m = 1 := h g (by simp)
    have ht : t.1 = ⟨0, g.m_pos⟩ := Fin.ext (by have := t.1.2; omega)
    show Circuit.run c t.2 (g.apply mem t.1) = runD c (g.apply mem ⟨0, g.m_pos⟩)
    rw [ht]
    exact run_eq_runD c (fun g' hg' => h g' (by simp [hg'])) t.2 _
theorem runD_nil (mem : ℕ → W) : runD ([] : Circuit W) mem = mem := rfl
theorem runD_append : ∀ (c₁ c₂ : Circuit W) mem, runD (c₁ ++ c₂) mem = runD c₂ (runD c₁ mem)
  | [], _, _ => rfl
  | g :: c, c₂, mem => runD_append c c₂ _
theorem cost_append (c₁ c₂ : Circuit W) :
    Circuit.cost (c₁ ++ c₂) = Circuit.cost c₁ + Circuit.cost c₂ := by
  simp [Circuit.cost]
theorem det_append {c₁ c₂ : Circuit W} (h₁ : Circuit.Deterministic c₁)
    (h₂ : Circuit.Deterministic c₂) : Circuit.Deterministic (c₁ ++ c₂) := by
  intro g hg; rcases List.mem_append.1 hg with h | h
  · exact h₁ g h
  · exact h₂ g h
theorem arity_append {c₁ c₂ : Circuit W} {K : ℕ} (h₁ : Circuit.MaxArity c₁ K)
    (h₂ : Circuit.MaxArity c₂ K) : Circuit.MaxArity (c₁ ++ c₂) K := by
  intro g hg; rcases List.mem_append.1 hg with h | h
  · exact h₁ g h
  · exact h₂ g h
theorem det_nil : Circuit.Deterministic ([] : Circuit W) := fun _ h => by simp at h
theorem arity_nil (K : ℕ) : Circuit.MaxArity ([] : Circuit W) K := fun _ h => by simp at h
def seqC (cs : List (Circuit W)) : Circuit W := cs.flatten
theorem cost_seqC : ∀ (cs : List (Circuit W)),
    Circuit.cost (seqC cs) = (cs.map Circuit.cost).sum
  | [] => rfl
  | c :: cs => by
    simp only [seqC, List.flatten_cons, List.map_cons, List.sum_cons]
    rw [cost_append]; rw [← cost_seqC cs]; rfl
theorem det_seqC (cs : List (Circuit W)) (h : ∀ c ∈ cs, Circuit.Deterministic c) :
    Circuit.Deterministic (seqC cs) := by
  intro g hg
  obtain ⟨c, hc, hgc⟩ := List.mem_flatten.1 hg
  exact h c hc g hgc
theorem arity_seqC (cs : List (Circuit W)) {K : ℕ} (h : ∀ c ∈ cs, Circuit.MaxArity c K) :
    Circuit.MaxArity (seqC cs) K := by
  intro g hg
  obtain ⟨c, hc, hgc⟩ := List.mem_flatten.1 hg
  exact h c hc g hgc
theorem cost_seqC_le (cs : List (Circuit W)) (B : ℕ) (h : ∀ c ∈ cs, Circuit.cost c ≤ B) :
    Circuit.cost (seqC cs) ≤ cs.length * B := by
  rw [cost_seqC]
  have := List.sum_le_card_nsmul (cs.map Circuit.cost) B (by simpa using h)
  simpa using this
end Basic
section GateOf
variable {W : Type} [Inhabited W]
def restrictL (L : List ℕ) (mem : ℕ → W) : ℕ → W := fun a => if a ∈ L then mem a else default
noncomputable def gateOf (L : List ℕ) (hL : L.Nodup) (G : (ℕ → W) → (ℕ → W)) : Gate W where
  k := L.length
  addr i := L.get i
  addr_inj := hL.injective_get
  m := 1
  m_pos := one_pos
  f v _ i := G (fun a => if h : a ∈ L then v ⟨L.idxOf a, List.idxOf_lt_length_iff.2 h⟩
      else default) (L.get i)
theorem apply_gateOf (L : List ℕ) (hL : L.Nodup) (G : (ℕ → W) → (ℕ → W)) (mem : ℕ → W) ρ :
    (gateOf L hL G).apply mem ρ = fun x => if x ∈ L then G (restrictL L mem) x else mem x := by
  funext x
  unfold Gate.apply
  have hext : (fun a => if h : a ∈ L then (fun i => mem (L.get i))
      ⟨L.idxOf a, List.idxOf_lt_length_iff.2 h⟩ else default) = restrictL L mem := by
    funext a; unfold restrictL
    by_cases h : a ∈ L
    · simp only [h, dite_true, if_true, List.get_eq_getElem]
      rw [List.getElem_idxOf]
    · simp [h]
  by_cases hx : ∃ i, (gateOf L hL G).addr i = x
  · rw [dif_pos hx]
    have hspec := Classical.choose_spec hx
    have hxL : x ∈ L := by
      obtain ⟨i, hi⟩ := hx; rw [← hi]; exact List.get_mem L i
    rw [if_pos hxL]
    refine Eq.trans (congrArg (G _) hspec) ?_
    exact congrArg (fun F => G F x) hext
  · rw [dif_neg hx]
    have hxL : x ∉ L := by
      intro hxL; apply hx
      obtain ⟨i, hi⟩ := List.get_of_mem hxL
      exact ⟨i, hi⟩
    rw [if_neg hxL]
noncomputable def opC (L : List ℕ) (hL : L.Nodup) (G : (ℕ → W) → (ℕ → W)) : Circuit W :=
  [gateOf L hL G]
theorem runD_opC (L : List ℕ) (hL : L.Nodup) (G : (ℕ → W) → (ℕ → W)) (mem : ℕ → W) :
    runD (opC L hL G) mem = fun x => if x ∈ L then G (restrictL L mem) x else mem x := by
  simp only [opC, runD]; rw [apply_gateOf]
theorem cost_opC (L : List ℕ) (hL : L.Nodup) (G : (ℕ → W) → (ℕ → W)) :
    Circuit.cost (opC L hL G) = L.length := by simp [opC, Circuit.cost, gateOf]
theorem det_opC (L : List ℕ) (hL : L.Nodup) (G : (ℕ → W) → (ℕ → W)) :
    Circuit.Deterministic (opC L hL G) := by
  intro g hg; simp [opC] at hg; subst hg; rfl
theorem arity_opC (L : List ℕ) (hL : L.Nodup) (G : (ℕ → W) → (ℕ → W)) {K : ℕ}
    (hK : L.length ≤ K) : Circuit.MaxArity (opC L hL G) K := by
  intro g hg; simp [opC] at hg; subst hg; exact hK
theorem runD_opC_of_reads (L : List ℕ) (hL : L.Nodup) (G : (ℕ → W) → (ℕ → W))
    (hG : ∀ mem x, x ∈ L → G (restrictL L mem) x = G mem x) (mem : ℕ → W) :
    runD (opC L hL G) mem = fun x => if x ∈ L then G mem x else mem x := by
  rw [runD_opC]; funext x; split_ifs with h
  · exact hG mem x h
  · rfl
end GateOf
end OptCompactLib
end
section
set_option autoImplicit false
namespace SmallX.Pack
open OblivCircuit OptCompactLib
def ent (b x i : ℕ) : ℕ := x / 2 ^ (b * i) % 2 ^ b
theorem ent_lt (b x i : ℕ) : ent b x i < 2 ^ b := Nat.mod_lt _ (Nat.two_pow_pos b)
def pk (b : ℕ) : ℕ → (ℕ → ℕ) → ℕ
  | 0, _ => 0
  | B + 1, v => pk b B v + (v B % 2 ^ b) * 2 ^ (b * B)
theorem pk_lt (b : ℕ) : ∀ (B : ℕ) (v : ℕ → ℕ), pk b B v < 2 ^ (b * B)
  | 0, _ => by simp [pk]
  | B + 1, v => by
    have ih := pk_lt b B v
    have h1 : v B % 2 ^ b + 1 ≤ 2 ^ b := Nat.mod_lt _ (Nat.two_pow_pos b)
    have h2 : (v B % 2 ^ b) * 2 ^ (b * B) + 2 ^ (b * B) ≤ 2 ^ b * 2 ^ (b * B) := by
      have := Nat.mul_le_mul_right (2 ^ (b * B)) h1
      rw [Nat.add_mul, one_mul] at this; exact this
    have h3 : 2 ^ (b * (B + 1)) = 2 ^ b * 2 ^ (b * B) := by
      rw [← pow_add]; congr 1; ring
    show pk b B v + (v B % 2 ^ b) * 2 ^ (b * B) < 2 ^ (b * (B + 1))
    omega
theorem ent_pk (b : ℕ) : ∀ (B : ℕ) (v : ℕ → ℕ) (i : ℕ), i < B → ent b (pk b B v) i = v i % 2 ^ b
  | 0, _, _, h => absurd h (Nat.not_lt_zero _)
  | B + 1, v, i, hi => by
    have hP := pk_lt b B v
    show (pk b B v + (v B % 2 ^ b) * 2 ^ (b * B)) / 2 ^ (b * i) % 2 ^ b = v i % 2 ^ b
    rcases Nat.lt_succ_iff_lt_or_eq.1 hi with h | h
    · have e1 : 2 ^ (b * B) = 2 ^ (b * i) * (2 ^ b * 2 ^ (b * (B - i - 1))) := by
        rw [← pow_add, ← pow_add]; congr 1
        have : B = i + 1 + (B - i - 1) := by omega
        conv_lhs => rw [this]
        ring
      rw [e1, show (v B % 2 ^ b) * (2 ^ (b * i) * (2 ^ b * 2 ^ (b * (B - i - 1)))) =
        ((v B % 2 ^ b) * 2 ^ (b * (B - i - 1))) * 2 ^ b * 2 ^ (b * i) by ring,
        Nat.add_mul_div_right _ _ (Nat.two_pow_pos _), Nat.add_mul_mod_self_right]
      exact ent_pk b B v i h
    · subst h
      rw [Nat.add_mul_div_right _ _ (Nat.two_pow_pos _), Nat.div_eq_of_lt hP, zero_add,
        Nat.mod_mod]
variable {w : ℕ}
def pv (b B base N : ℕ) (mem : ℕ → Word w) : Fin N → ℕ :=
  fun e => ent b (mem (base + e.val / B)).val (e.val % B)
section Cmp
variable {N : ℕ}
def cfold (cs : List (Comparator N)) (v : Fin N → ℕ) : Fin N → ℕ :=
  cs.foldl (fun acc c => c.apply acc) v
theorem cfold_append (c₁ c₂ : List (Comparator N)) (v : Fin N → ℕ) :
    cfold (c₁ ++ c₂) v = cfold c₂ (cfold c₁ v) := by simp [cfold, List.foldl_append]
theorem cfold_local (S : Fin N → Prop) :
    ∀ (cs : List (Comparator N)), (∀ c ∈ cs, S c.i ∧ S c.j) →
    ∀ (v v' : Fin N → ℕ), (∀ e, S e → v e = v' e) → ∀ e, S e → cfold cs v e = cfold cs v' e
  | [], _, v, v', h, e, he => h e he
  | c :: cs, hcs, v, v', h, e, he => by
    simp only [cfold, List.foldl_cons]
    refine cfold_local S cs (fun d hd => hcs d (List.mem_cons_of_mem _ hd)) _ _ ?_ e he
    intro t ht
    have hc := hcs c List.mem_cons_self
    unfold Comparator.apply
    rw [h _ hc.1, h _ hc.2, h t ht]
theorem cfold_outside (cs : List (Comparator N)) (v : Fin N → ℕ) (e : Fin N)
    (he : ∀ c ∈ cs, e ≠ c.i ∧ e ≠ c.j) : cfold cs v e = v e :=
  foldl_comparators_outside cs v e he
theorem cfold_lt (M : ℕ) : ∀ (cs : List (Comparator N)) (v : Fin N → ℕ), (∀ e, v e < M) →
    ∀ e, cfold cs v e < M
  | [], v, h, e => h e
  | c :: cs, v, h, e => by
    simp only [cfold, List.foldl_cons]
    refine cfold_lt M cs _ ?_ e
    intro t; unfold Comparator.apply
    split_ifs
    · exact lt_of_le_of_lt (min_le_left _ _) (h _)
    · exact max_lt (h _) (h _)
    · exact h t
end Cmp
structure PG (N : ℕ) where
  us : List ℕ
  nd : us.Nodup
  cs : List (Comparator N)
variable {N : ℕ}
def PG.Local (B : ℕ) (g : PG N) : Prop := ∀ c ∈ g.cs, c.i.val / B ∈ g.us ∧ c.j.val / B ∈ g.us
def pgF (b B base : ℕ) (g : PG N) (mem : ℕ → Word w) (x : ℕ) : Word w :=
  ⟨pk b B (fun r => if h : r < B ∧ (x - base) * B + r < N then
      cfold g.cs (pv b B base N mem) ⟨_, h.2⟩ else 0) % 2 ^ w, Nat.mod_lt _ (Nat.two_pow_pos w)⟩
def pgL (base : ℕ) (g : PG N) : List ℕ := g.us.map (base + ·)
theorem pgL_nd (base : ℕ) (g : PG N) : (pgL base g).Nodup :=
  g.nd.map (fun _ _ h => Nat.add_left_cancel h)
noncomputable def pgC (b B base : ℕ) (g : PG N) : Circuit (Word w) :=
  @opC (Word w) ⟨⟨0, Nat.two_pow_pos w⟩⟩ (pgL base g) (pgL_nd base g) (pgF b B base g)
theorem mem_pgL {base : ℕ} {g : PG N} {x : ℕ} : x ∈ pgL base g ↔ base ≤ x ∧ x - base ∈ g.us := by
  unfold pgL; rw [List.mem_map]
  constructor
  · rintro ⟨u, hu, rfl⟩; exact ⟨by omega, by simpa using hu⟩
  · rintro ⟨h1, h2⟩; exact ⟨x - base, h2, by omega⟩
theorem pv_restrict (b B base : ℕ) (hB : 0 < B) (g : PG N) (mem : ℕ → Word w) (e : Fin N)
    (he : e.val / B ∈ g.us) :
    pv b B base N (@restrictL (Word w) ⟨⟨0, Nat.two_pow_pos w⟩⟩ (pgL base g) mem) e =
      pv b B base N mem e := by
  unfold pv restrictL
  rw [if_pos (mem_pgL.2 ⟨Nat.le_add_right _ _, by rw [Nat.add_sub_cancel_left]; exact he⟩)]
theorem pgF_reads (b B base : ℕ) (_hB : 0 < B) (g : PG N) (hg : g.Local B) (mem : ℕ → Word w)
    (x : ℕ) (hx : x ∈ pgL base g) :
    pgF b B base g (@restrictL (Word w) ⟨⟨0, Nat.two_pow_pos w⟩⟩ (pgL base g) mem) x =
      pgF b B base g mem x := by
  obtain ⟨hx1, hx2⟩ := mem_pgL.1 hx
  unfold pgF
  congr 3
  funext r
  split_ifs with h
  · refine cfold_local (fun e => e.val / B ∈ g.us) g.cs hg _ _
      (fun e he => pv_restrict b B base _hB g mem e he) _ ?_
    show ((x - base) * B + r) / B ∈ g.us
    rw [Nat.add_comm, Nat.add_mul_div_right _ _ _hB, Nat.div_eq_of_lt h.1, zero_add]; exact hx2
  · rfl
noncomputable def toC (b B base : ℕ) (gs : List (PG N)) : Circuit (Word w) :=
  gs.flatMap (pgC b B base)
theorem cost_toC (b B base : ℕ) :
    ∀ (gs : List (PG N)), Circuit.cost (toC (w := w) b B base gs) = (gs.map (fun g => g.us.length)).sum
  | [] => rfl
  | g :: gs => by
    simp only [toC, List.flatMap_cons, List.map_cons, List.sum_cons] at *
    rw [cost_append, ← cost_toC b B base gs]
    unfold pgC
    rw [cost_opC]; simp [pgL]; rfl
theorem det_toC (b B base : ℕ) (gs : List (PG N)) :
    Circuit.Deterministic (toC (w := w) b B base gs) := by
  intro g hg
  obtain ⟨p, _, hp⟩ := List.mem_flatMap.1 hg
  exact det_opC _ _ _ g hp
theorem arity_toC (b B base K : ℕ) (gs : List (PG N)) (h : ∀ g ∈ gs, g.us.length ≤ K) :
    Circuit.MaxArity (toC (w := w) b B base gs) K := by
  intro g hg
  obtain ⟨p, hp, hgp⟩ := List.mem_flatMap.1 hg
  exact arity_opC _ _ _ (by simpa [pgL] using h p hp) g hgp
theorem addr_toC (b B base : ℕ) (gs : List (PG N)) (g : Gate (Word w))
    (hg : g ∈ toC (w := w) b B base gs) (i : Fin g.k) :
    ∃ p ∈ gs, ∃ u ∈ p.us, g.addr i = base + u := by
  obtain ⟨p, hp, hgp⟩ := List.mem_flatMap.1 hg
  unfold pgC opC at hgp
  simp only [List.mem_singleton] at hgp
  subst hgp
  refine ⟨p, hp, ?_⟩
  have := List.get_mem (pgL base p) i
  obtain ⟨u, hu, he⟩ := List.mem_map.1 this
  exact ⟨u, hu, he.symm⟩
end SmallX.Pack
end
section
set_option autoImplicit false
namespace SmallX.PSort
open SmallX.Pack
def chunk {α : Type} (B u : ℕ) (l : List α) : List α := (l.drop (u * B)).take B
theorem flatten_chunks {α : Type} (B : ℕ) (l : List α) : ∀ a : ℕ,
    ((List.range a).map (fun u => chunk B u l)).flatten = l.take (a * B)
  | 0 => by simp
  | a + 1 => by
    rw [List.range_succ, List.map_append, List.flatten_append, flatten_chunks B l a]
    simp only [List.map_cons, List.map_nil, List.flatten_cons, List.flatten_nil, List.append_nil,
      chunk]
    rw [show (a + 1) * B = a * B + B by ring, List.take_add]
theorem mem_chunk {α : Type} {B u : ℕ} {l : List α} {c : α} (h : c ∈ chunk B u l) :
    ∃ r, r < B ∧ ∃ hr : u * B + r < l.length, l[u * B + r] = c := by
  unfold chunk at h
  obtain ⟨r, hr, he⟩ := List.mem_iff_getElem.1 h
  rw [List.length_take, List.length_drop] at hr
  refine ⟨r, by omega, by omega, ?_⟩
  rw [← he, List.getElem_take, List.getElem_drop]
theorem cmp_eq {N : ℕ} {c d : Comparator N} (h1 : c.i = d.i) (h2 : c.j = d.j) : c = d := by
  cases c; cases d; simp only at h1 h2; subst h1; subst h2; rfl
theorem mem_shift {m N o : ℕ} (net : ComparatorNetwork m) (h : o + m ≤ N) {c : Comparator N}
    (hc : c ∈ (net.shiftEmbed N o h).comparators) :
    o ≤ c.i.val ∧ c.i.val < o + m ∧ o ≤ c.j.val ∧ c.j.val < o + m := by
  unfold ComparatorNetwork.shiftEmbed at hc
  obtain ⟨d, _, rfl⟩ := List.mem_map.1 hc
  have := d.i.2; have := d.j.2
  dsimp; omega
theorem shift_shift {m n N o₁ o₂ : ℕ} (net : ComparatorNetwork m) (h₁ : o₁ + m ≤ n)
    (h₂ : o₂ + n ≤ N) :
    ((net.shiftEmbed n o₁ h₁).shiftEmbed N o₂ h₂).comparators =
      (net.shiftEmbed N (o₂ + o₁) (by omega)).comparators := by
  simp only [ComparatorNetwork.shiftEmbed, List.map_map]
  apply List.map_congr_left
  intro c _
  exact cmp_eq (Fin.ext (by simp; omega)) (Fin.ext (by simp; omega))
theorem shift_append {m N o : ℕ} (l₁ l₂ : List (Comparator m)) (h : o + m ≤ N) :
    ((⟨l₁ ++ l₂⟩ : ComparatorNetwork m).shiftEmbed N o h).comparators =
      ((⟨l₁⟩ : ComparatorNetwork m).shiftEmbed N o h).comparators ++
      ((⟨l₂⟩ : ComparatorNetwork m).shiftEmbed N o h).comparators := by
  simp [ComparatorNetwork.shiftEmbed]
theorem layer_get (k N o : ℕ) (h : o + 2 ^ (k + 1) ≤ N) (idx : ℕ)
    (hi : idx < ((bitonicCompareLayer k).shiftEmbed N o h).comparators.length) :
    (((bitonicCompareLayer k).shiftEmbed N o h).comparators[idx]).i.val = o + idx ∧
    (((bitonicCompareLayer k).shiftEmbed N o h).comparators[idx]).j.val = o + idx + 2 ^ k := by
  simp [ComparatorNetwork.shiftEmbed, bitonicCompareLayer]
  omega
theorem cross_get (k N o : ℕ) (h : o + 2 ^ (k + 1) ≤ N) (idx : ℕ)
    (hi : idx < ((bitonicCrossLayer k).shiftEmbed N o h).comparators.length) :
    (((bitonicCrossLayer k).shiftEmbed N o h).comparators[idx]).i.val = o + idx ∧
    (((bitonicCrossLayer k).shiftEmbed N o h).comparators[idx]).j.val =
      o + (2 ^ (k + 1) - 1 - idx) := by
  simp [ComparatorNetwork.shiftEmbed, bitonicCrossLayer]
theorem layer_len (k N o : ℕ) (h : o + 2 ^ (k + 1) ≤ N) :
    ((bitonicCompareLayer k).shiftEmbed N o h).comparators.length = 2 ^ k := by
  simp [ComparatorNetwork.shiftEmbed, bitonicCompareLayer]
theorem cross_len (k N o : ℕ) (h : o + 2 ^ (k + 1) ≤ N) :
    ((bitonicCrossLayer k).shiftEmbed N o h).comparators.length = 2 ^ k := by
  simp [ComparatorNetwork.shiftEmbed, bitonicCrossLayer]
theorem shift_shift' {m n N o₁ o₂ o₃ : ℕ} (net : ComparatorNetwork m) (h₁ : o₁ + m ≤ n)
    (h₂ : o₂ + n ≤ N) (h₃ : o₃ + m ≤ N) (h : o₃ = o₂ + o₁) :
    ((net.shiftEmbed n o₁ h₁).shiftEmbed N o₂ h₂).comparators =
      (net.shiftEmbed N o₃ h₃).comparators := by
  subst h; exact shift_shift net h₁ h₂
theorem div_same (k β o e : ℕ) (hk : k ≤ β) (ho : 2 ^ k ∣ o) (h1 : o ≤ e) (h2 : e < o + 2 ^ k) :
    e / 2 ^ β = o / 2 ^ β := by
  obtain ⟨q, rfl⟩ := ho
  have hβ : 2 ^ β = 2 ^ k * 2 ^ (β - k) := by rw [← pow_add]; congr 1; omega
  have hk0 : 0 < 2 ^ k := Nat.two_pow_pos k
  obtain ⟨r, rfl⟩ : ∃ r, e = 2 ^ k * q + r := ⟨e - 2 ^ k * q, by omega⟩
  rw [hβ, ← Nat.div_div_eq_div_mul, ← Nat.div_div_eq_div_mul]
  congr 1
  rw [show 2 ^ k * q + r = r + q * 2 ^ k by ring, Nat.add_mul_div_right _ _ hk0,
    Nat.div_eq_of_lt (by omega), zero_add, Nat.mul_div_cancel_left _ hk0]
theorem div_blk (q t s B : ℕ) (hs : s < B) : (q * B + t * B + s) / B = q + t := by
  have hB : 0 < B := by omega
  rw [show q * B + t * B + s = s + (q + t) * B by ring, Nat.add_mul_div_right _ _ hB,
    Nat.div_eq_of_lt hs, zero_add]
variable {N : ℕ}
def pg2 (x y : ℕ) (cs : List (Comparator N)) : PG N := ⟨[x, y].dedup, List.nodup_dedup _, cs⟩
def one (β k o : ℕ) (net : ComparatorNetwork (2 ^ k)) : List (PG N) :=
  if h : o + 2 ^ k ≤ N then [pg2 (o / 2 ^ β) (o / 2 ^ β) (net.shiftEmbed N o h).comparators]
  else []
def layerG (β k o : ℕ) : List (PG N) :=
  if h : o + 2 ^ (k + 1) ≤ N then (List.range (2 ^ (k - β))).map (fun u =>
    pg2 (o / 2 ^ β + u) (o / 2 ^ β + u + 2 ^ (k - β))
      (chunk (2 ^ β) u ((bitonicCompareLayer k).shiftEmbed N o h).comparators))
  else []
def crossG (β k o : ℕ) : List (PG N) :=
  if h : o + 2 ^ (k + 1) ≤ N then (List.range (2 ^ (k - β))).map (fun u =>
    pg2 (o / 2 ^ β + u) (o / 2 ^ β + (2 * 2 ^ (k - β) - 1 - u))
      (chunk (2 ^ β) u ((bitonicCrossLayer k).shiftEmbed N o h).comparators))
  else []
def mergeG (β : ℕ) : ℕ → ℕ → List (PG N)
  | 0, o => one β 0 o (bitonicMerge 0)
  | k + 1, o => if k + 1 ≤ β then one β (k + 1) o (bitonicMerge (k + 1))
      else layerG β k o ++ mergeG β k o ++ mergeG β k (o + 2 ^ k)
def sortG (β : ℕ) : ℕ → ℕ → List (PG N)
  | 0, o => one β 0 o (bitonicSort 0)
  | k + 1, o => if k + 1 ≤ β then one β (k + 1) o (bitonicSort (k + 1))
      else sortG β k o ++ sortG β k (o + 2 ^ k) ++ crossG β k o ++ mergeG β k o ++
        mergeG β k (o + 2 ^ k)
theorem one_cs (β k o : ℕ) (net : ComparatorNetwork (2 ^ k)) (h : o + 2 ^ k ≤ N) :
    (one β k o net).flatMap PG.cs = (net.shiftEmbed N o h).comparators := by
  simp [one, h, pg2]
theorem chunks_cs (β k : ℕ) (hk : β ≤ k) (L : List (Comparator N)) (hL : L.length = 2 ^ k)
    (f g : ℕ → ℕ) :
    ((List.range (2 ^ (k - β))).map (fun u => pg2 (f u) (g u) (chunk (2 ^ β) u L))).flatMap
      PG.cs = L := by
  rw [List.flatMap_map]
  have : (fun u => (pg2 (f u) (g u) (chunk (2 ^ β) u L)).cs) = fun u => chunk (2 ^ β) u L := rfl
  rw [this, List.flatMap_def, flatten_chunks, ← pow_add, Nat.sub_add_cancel hk, ← hL,
    List.take_length]
theorem layer_cs (β k o : ℕ) (hk : β ≤ k) (h : o + 2 ^ (k + 1) ≤ N) :
    (layerG β k o).flatMap PG.cs = ((bitonicCompareLayer k).shiftEmbed N o h).comparators := by
  unfold layerG; rw [dif_pos h]; exact chunks_cs β k hk _ (layer_len k N o h) _ _
theorem cross_cs (β k o : ℕ) (hk : β ≤ k) (h : o + 2 ^ (k + 1) ≤ N) :
    (crossG β k o).flatMap PG.cs = ((bitonicCrossLayer k).shiftEmbed N o h).comparators := by
  unfold crossG; rw [dif_pos h]; exact chunks_cs β k hk _ (cross_len k N o h) _ _
theorem pow_succ_le (k o N : ℕ) (h : o + 2 ^ (k + 1) ≤ N) : o + 2 ^ k ≤ N ∧ o + 2 ^ k + 2 ^ k ≤ N := by
  rw [pow_succ] at h; omega
theorem merge_split (k o : ℕ) (h : o + 2 ^ (k + 1) ≤ N) :
    ((bitonicMerge (k + 1)).shiftEmbed N o h).comparators =
      ((bitonicCompareLayer k).shiftEmbed N o h).comparators ++
      ((bitonicMerge k).shiftEmbed N o (pow_succ_le k o N h).1).comparators ++
      ((bitonicMerge k).shiftEmbed N (o + 2 ^ k) (pow_succ_le k o N h).2).comparators := by
  simp only [bitonicMerge]
  rw [shift_append, shift_append]
  congr 1; congr 1
  all_goals exact shift_shift' _ (by rw [pow_succ]; omega) _ _ (by omega)
theorem sort_split (k o : ℕ) (h : o + 2 ^ (k + 1) ≤ N) :
    ((bitonicSort (k + 1)).shiftEmbed N o h).comparators =
      ((bitonicSort k).shiftEmbed N o (pow_succ_le k o N h).1).comparators ++
      ((bitonicSort k).shiftEmbed N (o + 2 ^ k) (pow_succ_le k o N h).2).comparators ++
      ((bitonicCrossLayer k).shiftEmbed N o h).comparators ++
      ((bitonicMerge k).shiftEmbed N o (pow_succ_le k o N h).1).comparators ++
      ((bitonicMerge k).shiftEmbed N (o + 2 ^ k) (pow_succ_le k o N h).2).comparators := by
  simp only [bitonicSort]
  rw [shift_append, shift_append, shift_append, shift_append]
  congr 1; congr 1; congr 1; congr 1
  all_goals exact shift_shift' _ (by rw [pow_succ]; omega) _ _ (by omega)
theorem merge_cs (β : ℕ) : ∀ (k o : ℕ) (h : o + 2 ^ k ≤ N),
    (mergeG β k o).flatMap PG.cs = ((bitonicMerge k).shiftEmbed N o h).comparators
  | 0, o, h => one_cs β 0 o _ h
  | k + 1, o, h => by
    unfold mergeG
    split_ifs with hk
    · exact one_cs β _ o _ h
    · rw [List.flatMap_append, List.flatMap_append, layer_cs β k o (by omega) h,
        merge_cs β k o (pow_succ_le k o N h).1, merge_cs β k (o + 2 ^ k) (pow_succ_le k o N h).2,
        merge_split]
theorem sort_cs (β : ℕ) : ∀ (k o : ℕ) (h : o + 2 ^ k ≤ N),
    (sortG β k o).flatMap PG.cs = ((bitonicSort k).shiftEmbed N o h).comparators
  | 0, o, h => one_cs β 0 o _ h
  | k + 1, o, h => by
    unfold sortG
    split_ifs with hk
    · exact one_cs β _ o _ h
    · simp only [List.flatMap_append]
      rw [sort_cs β k o (pow_succ_le k o N h).1, sort_cs β k (o + 2 ^ k) (pow_succ_le k o N h).2,
        cross_cs β k o (by omega) h, merge_cs β k o (pow_succ_le k o N h).1,
        merge_cs β k (o + 2 ^ k) (pow_succ_le k o N h).2, sort_split]
theorem mem_pg2_us {x y u : ℕ} {cs : List (Comparator N)} :
    u ∈ (pg2 x y cs).us ↔ u = x ∨ u = y := by
  simp [pg2, List.mem_dedup]
theorem one_local (β k o : ℕ) (hk : k ≤ β) (ho : 2 ^ k ∣ o) (net : ComparatorNetwork (2 ^ k)) :
    ∀ g ∈ (one β k o net : List (PG N)), g.Local (2 ^ β) := by
  intro g hg
  unfold one at hg
  split_ifs at hg with h
  · simp only [List.mem_singleton] at hg
    subst hg
    intro c hc
    obtain ⟨h1, h2, h3, h4⟩ := mem_shift net h hc
    rw [mem_pg2_us, mem_pg2_us]
    exact ⟨Or.inl (div_same k β o _ hk ho h1 h2), Or.inl (div_same k β o _ hk ho h3 h4)⟩
  · simp at hg
theorem two_pow_split (β k : ℕ) (hk : β ≤ k) : 2 ^ k = 2 ^ (k - β) * 2 ^ β := by
  rw [← pow_add, Nat.sub_add_cancel hk]
theorem layer_local (β k o : ℕ) (hk : β ≤ k) (ho : 2 ^ β ∣ o) :
    ∀ g ∈ (layerG β k o : List (PG N)), g.Local (2 ^ β) := by
  intro g hg
  unfold layerG at hg
  split_ifs at hg with h
  · obtain ⟨u, _, rfl⟩ := List.mem_map.1 hg
    intro c hc
    obtain ⟨r, hr, hidx, rfl⟩ := mem_chunk hc
    obtain ⟨hi, hj⟩ := layer_get k N o h _ hidx
    obtain ⟨q, rfl⟩ := ho
    have hq : 2 ^ β * q / 2 ^ β = q := Nat.mul_div_cancel_left _ (Nat.two_pow_pos β)
    rw [mem_pg2_us, mem_pg2_us, hi, hj, hq, two_pow_split β k hk]
    constructor
    · left
      rw [show 2 ^ β * q + (u * 2 ^ β + r) = q * 2 ^ β + u * 2 ^ β + r by ring, div_blk _ _ _ _ hr]
    · right
      rw [show 2 ^ β * q + (u * 2 ^ β + r) + 2 ^ (k - β) * 2 ^ β =
        q * 2 ^ β + (u + 2 ^ (k - β)) * 2 ^ β + r by ring, div_blk _ _ _ _ hr]; ring
  · simp at hg
theorem cross_local (β k o : ℕ) (hk : β ≤ k) (ho : 2 ^ β ∣ o) :
    ∀ g ∈ (crossG β k o : List (PG N)), g.Local (2 ^ β) := by
  intro g hg
  unfold crossG at hg
  split_ifs at hg with h
  · obtain ⟨u, _, rfl⟩ := List.mem_map.1 hg
    intro c hc
    obtain ⟨r, hr, hidx, rfl⟩ := mem_chunk hc
    have hlen := cross_len k N o h
    obtain ⟨hi, hj⟩ := cross_get k N o h _ hidx
    obtain ⟨q, rfl⟩ := ho
    have hq : 2 ^ β * q / 2 ^ β = q := Nat.mul_div_cancel_left _ (Nat.two_pow_pos β)
    rw [mem_pg2_us, mem_pg2_us, hi, hj, hq, pow_succ, two_pow_split β k hk] at *
    generalize 2 ^ β = B at *
    generalize 2 ^ (k - β) = a at *
    have hua : u < a := by
      have : u * B < a * B := by omega
      exact Nat.lt_of_mul_lt_mul_right this
    have hB1 : 1 ≤ B := by
      rcases Nat.eq_zero_or_pos B with h0 | h0
      · subst h0; simp at hr
      · exact h0
    have e1 : (2 * a - 1 - u) * B + u * B + B = 2 * (a * B) := by
      rw [← Nat.add_mul, ← Nat.succ_mul, ← Nat.mul_assoc]; congr 1; omega
    have e2 : q * B = B * q := Nat.mul_comm _ _
    constructor
    · left
      rw [show B * q + (u * B + r) = q * B + u * B + r by ring, div_blk _ _ _ _ hr]
    · right
      rw [show B * q + (a * B * 2 - 1 - (u * B + r)) =
        q * B + (2 * a - 1 - u) * B + (B - 1 - r) by omega,
        div_blk _ _ _ _ (by omega)]
  · simp at hg
theorem dvd_of_succ (k o : ℕ) (h : 2 ^ (k + 1) ∣ o) : 2 ^ k ∣ o ∧ 2 ^ k ∣ o + 2 ^ k := by
  have : 2 ^ k ∣ o := (pow_dvd_pow 2 (Nat.le_succ k)).trans h
  exact ⟨this, dvd_add this dvd_rfl⟩
theorem merge_local (β : ℕ) : ∀ (k o : ℕ), 2 ^ k ∣ o →
    ∀ g ∈ (mergeG β k o : List (PG N)), g.Local (2 ^ β)
  | 0, o, ho => one_local β 0 o (Nat.zero_le _) ho _
  | k + 1, o, ho => by
    unfold mergeG
    split_ifs with hk
    · exact one_local β _ o hk ho _
    · obtain ⟨h1, h2⟩ := dvd_of_succ k o ho
      intro g hg
      simp only [List.mem_append] at hg
      rcases hg with (hg | hg) | hg
      · exact layer_local β k o (by omega)
          ((pow_dvd_pow 2 (by omega : β ≤ k)).trans h1) g hg
      · exact merge_local β k o h1 g hg
      · exact merge_local β k (o + 2 ^ k) h2 g hg
theorem sort_local (β : ℕ) : ∀ (k o : ℕ), 2 ^ k ∣ o →
    ∀ g ∈ (sortG β k o : List (PG N)), g.Local (2 ^ β)
  | 0, o, ho => one_local β 0 o (Nat.zero_le _) ho _
  | k + 1, o, ho => by
    unfold sortG
    split_ifs with hk
    · exact one_local β _ o hk ho _
    · obtain ⟨h1, h2⟩ := dvd_of_succ k o ho
      intro g hg
      simp only [List.mem_append] at hg
      rcases hg with (((hg | hg) | hg) | hg) | hg
      · exact sort_local β k o h1 g hg
      · exact sort_local β k (o + 2 ^ k) h2 g hg
      · exact cross_local β k o (by omega)
          ((pow_dvd_pow 2 (by omega : β ≤ k)).trans h1) g hg
      · exact merge_local β k o h1 g hg
      · exact merge_local β k (o + 2 ^ k) h2 g hg
theorem one_len (β k o : ℕ) (net : ComparatorNetwork (2 ^ k)) :
    (one β k o net : List (PG N)).length ≤ 1 := by
  unfold one; split_ifs <;> simp
theorem layer_len_le (β k o : ℕ) : (layerG β k o : List (PG N)).length ≤ 2 ^ (k - β) := by
  unfold layerG; split_ifs <;> simp
theorem cross_len_le (β k o : ℕ) : (crossG β k o : List (PG N)).length ≤ 2 ^ (k - β) := by
  unfold crossG; split_ifs <;> simp
theorem pow_sub_succ (β k : ℕ) (hk : ¬ k + 1 ≤ β) : 2 ^ (k + 1 - β) = 2 * 2 ^ (k - β) := by
  rw [show k + 1 - β = (k - β) + 1 by omega, pow_succ]; ring
theorem merge_len (β : ℕ) : ∀ (k o : ℕ), (mergeG β k o : List (PG N)).length ≤ 2 ^ (k - β) * (k + 1)
  | 0, o => by simpa [mergeG] using one_len (N := N) β 0 o _
  | k + 1, o => by
    unfold mergeG
    split_ifs with hk
    · exact (one_len β _ o _).trans (Nat.mul_le_mul (Nat.one_le_two_pow) (by omega : 1 ≤ k + 1 + 1))
    · simp only [List.length_append]
      have h1 := layer_len_le (N := N) β k o
      have h2 := merge_len β k o
      have h3 := merge_len β k (o + 2 ^ k)
      rw [pow_sub_succ β k hk]
      nlinarith
theorem sort_len (β : ℕ) : ∀ (k o : ℕ),
    (sortG β k o : List (PG N)).length ≤ 2 ^ (k - β) * (k + 1) ^ 2
  | 0, o => by simpa [sortG] using one_len (N := N) β 0 o _
  | k + 1, o => by
    unfold sortG
    split_ifs with hk
    · exact (one_len β _ o _).trans (Nat.mul_le_mul (Nat.one_le_two_pow)
        (Nat.one_le_pow _ _ (by omega) : 1 ≤ (k + 1 + 1) ^ 2))
    · simp only [List.length_append]
      have h1 := cross_len_le (N := N) β k o
      have h2 := merge_len (N := N) β k o
      have h3 := merge_len (N := N) β k (o + 2 ^ k)
      have h4 := sort_len β k o
      have h5 := sort_len β k (o + 2 ^ k)
      rw [pow_sub_succ β k hk]
      nlinarith
theorem pg2_len {x y : ℕ} {cs : List (Comparator N)} : (pg2 x y cs).us.length ≤ 2 :=
  (List.dedup_sublist _).length_le.trans (by simp)
theorem one_ar (β k o : ℕ) (net : ComparatorNetwork (2 ^ k)) :
    ∀ g ∈ (one β k o net : List (PG N)), g.us.length ≤ 2 := by
  unfold one; split_ifs <;> simp [pg2_len]
theorem layer_ar (β k o : ℕ) : ∀ g ∈ (layerG β k o : List (PG N)), g.us.length ≤ 2 := by
  unfold layerG; split_ifs
  · intro g hg; obtain ⟨u, _, rfl⟩ := List.mem_map.1 hg; exact pg2_len
  · simp
theorem cross_ar (β k o : ℕ) : ∀ g ∈ (crossG β k o : List (PG N)), g.us.length ≤ 2 := by
  unfold crossG; split_ifs
  · intro g hg; obtain ⟨u, _, rfl⟩ := List.mem_map.1 hg; exact pg2_len
  · simp
theorem merge_ar (β : ℕ) : ∀ (k o : ℕ), ∀ g ∈ (mergeG β k o : List (PG N)), g.us.length ≤ 2
  | 0, o => one_ar β 0 o _
  | k + 1, o => by
    unfold mergeG
    split_ifs
    · exact one_ar β _ o _
    · intro g hg
      simp only [List.mem_append] at hg
      rcases hg with (hg | hg) | hg
      · exact layer_ar β k o g hg
      · exact merge_ar β k o g hg
      · exact merge_ar β k _ g hg
theorem sort_ar (β : ℕ) : ∀ (k o : ℕ), ∀ g ∈ (sortG β k o : List (PG N)), g.us.length ≤ 2
  | 0, o => one_ar β 0 o _
  | k + 1, o => by
    unfold sortG
    split_ifs
    · exact one_ar β _ o _
    · intro g hg
      simp only [List.mem_append] at hg
      rcases hg with (((hg | hg) | hg) | hg) | hg
      · exact sort_ar β k o g hg
      · exact sort_ar β k _ g hg
      · exact cross_ar β k o g hg
      · exact merge_ar β k o g hg
      · exact merge_ar β k _ g hg
def WordsIn (β e : ℕ) (gs : List (PG N)) : Prop := ∀ g ∈ gs, ∀ u ∈ g.us, u * 2 ^ β < e
theorem one_words (β k o : ℕ) (net : ComparatorNetwork (2 ^ k)) :
    WordsIn β (o + 2 ^ k) (one β k o net : List (PG N)) := by
  unfold one WordsIn; split_ifs
  · intro g hg u hu
    simp only [List.mem_singleton] at hg; subst hg
    rw [mem_pg2_us] at hu
    have := Nat.div_mul_le_self o (2 ^ β)
    have := Nat.two_pow_pos k
    rcases hu with rfl | rfl <;> omega
  · simp
theorem layer_words (β k o : ℕ) (hk : β ≤ k) (ho : 2 ^ β ∣ o) :
    WordsIn β (o + 2 ^ (k + 1)) (layerG β k o : List (PG N)) := by
  unfold layerG WordsIn; split_ifs
  · intro g hg x hx
    obtain ⟨u, hu, rfl⟩ := List.mem_map.1 hg
    rw [List.mem_range] at hu
    obtain ⟨q, rfl⟩ := ho
    rw [mem_pg2_us, Nat.mul_div_cancel_left _ (Nat.two_pow_pos β)] at hx
    rw [pow_succ, two_pow_split β k hk]
    have h1 : (u + 1) * 2 ^ β ≤ 2 ^ (k - β) * 2 ^ β := Nat.mul_le_mul_right _ hu
    have hB := Nat.two_pow_pos β
    rcases hx with rfl | rfl
    · nlinarith
    · nlinarith
  · simp
theorem cross_words (β k o : ℕ) (hk : β ≤ k) (ho : 2 ^ β ∣ o) :
    WordsIn β (o + 2 ^ (k + 1)) (crossG β k o : List (PG N)) := by
  unfold crossG WordsIn; split_ifs
  · intro g hg x hx
    obtain ⟨u, hu, rfl⟩ := List.mem_map.1 hg
    rw [List.mem_range] at hu
    obtain ⟨q, rfl⟩ := ho
    rw [mem_pg2_us, Nat.mul_div_cancel_left _ (Nat.two_pow_pos β)] at hx
    rw [pow_succ, two_pow_split β k hk]
    have h1 : (u + 1) * 2 ^ β ≤ 2 ^ (k - β) * 2 ^ β := Nat.mul_le_mul_right _ hu
    have h2 : (2 * 2 ^ (k - β) - 1 - u + 1) * 2 ^ β ≤ (2 * 2 ^ (k - β)) * 2 ^ β :=
      Nat.mul_le_mul_right _ (by omega)
    have hB := Nat.two_pow_pos β
    rcases hx with rfl | rfl
    · nlinarith
    · nlinarith
  · simp
theorem words_mono {β e e' : ℕ} {gs : List (PG N)} (h : WordsIn β e gs) (he : e ≤ e') :
    WordsIn β e' gs := fun g hg u hu => lt_of_lt_of_le (h g hg u hu) he
theorem words_append {β e : ℕ} {g₁ g₂ : List (PG N)} (h₁ : WordsIn β e g₁) (h₂ : WordsIn β e g₂) :
    WordsIn β e (g₁ ++ g₂) := by
  intro g hg; rcases List.mem_append.1 hg with h | h
  · exact h₁ g h
  · exact h₂ g h
theorem merge_words (β : ℕ) : ∀ (k o : ℕ), 2 ^ k ∣ o →
    WordsIn β (o + 2 ^ k) (mergeG β k o : List (PG N))
  | 0, o, _ => one_words β 0 o _
  | k + 1, o, ho => by
    unfold mergeG
    split_ifs with hk
    · exact one_words β _ o _
    · obtain ⟨h1, h2⟩ := dvd_of_succ k o ho
      have e : o + 2 ^ k + 2 ^ k = o + 2 ^ (k + 1) := by rw [pow_succ]; ring
      refine words_append (words_append (layer_words β k o (by omega)
        ((pow_dvd_pow 2 (by omega : β ≤ k)).trans h1)) ?_) ?_
      · exact words_mono (merge_words β k o h1) (by rw [pow_succ]; omega)
      · exact words_mono (merge_words β k _ h2) e.le
theorem sort_words (β : ℕ) : ∀ (k o : ℕ), 2 ^ k ∣ o →
    WordsIn β (o + 2 ^ k) (sortG β k o : List (PG N))
  | 0, o, _ => one_words β 0 o _
  | k + 1, o, ho => by
    unfold sortG
    split_ifs with hk
    · exact one_words β _ o _
    · obtain ⟨h1, h2⟩ := dvd_of_succ k o ho
      have e : o + 2 ^ k + 2 ^ k = o + 2 ^ (k + 1) := by rw [pow_succ]; ring
      have e' : o + 2 ^ k ≤ o + 2 ^ (k + 1) := by rw [pow_succ]; omega
      refine words_append (words_append (words_append (words_append ?_ ?_) ?_) ?_) ?_
      · exact words_mono (sort_words β k o h1) e'
      · exact words_mono (sort_words β k _ h2) e.le
      · exact cross_words β k o (by omega) ((pow_dvd_pow 2 (by omega : β ≤ k)).trans h1)
      · exact words_mono (merge_words β k o h1) e'
      · exact words_mono (merge_words β k _ h2) e.le
theorem shift_self {m : ℕ} (net : ComparatorNetwork m) (h : 0 + m ≤ m) :
    (net.shiftEmbed m 0 h).comparators = net.comparators := by
  simp only [ComparatorNetwork.shiftEmbed]
  conv_rhs => rw [← List.map_id net.comparators]
  apply List.map_congr_left
  intro c _
  exact cmp_eq (Fin.ext (by simp)) (Fin.ext (by simp))
noncomputable def psortC {w : ℕ} (b β K base : ℕ) : OblivCircuit.Circuit (OblivCircuit.Word w) :=
  toC b (2 ^ β) base (sortG β K 0 : List (PG (2 ^ K)))
variable {w : ℕ}
theorem cfold_perm {n : ℕ} : ∀ (cs : List (Comparator n)) (v : Fin n → ℕ),
    ∃ σ : Equiv.Perm (Fin n), cfold cs v = v ∘ σ
  | [], v => ⟨1, rfl⟩
  | c :: cs, v => by
    have h1 : ∃ τ : Equiv.Perm (Fin n), c.apply v = v ∘ τ := by
      by_cases h : v c.i ≤ v c.j
      · refine ⟨1, ?_⟩
        funext k; unfold Comparator.apply
        by_cases hki : k = c.i
        · subst hki; simp [min_eq_left h]
        · by_cases hkj : k = c.j
          · subst hkj; simp [hki, max_eq_right h]
          · simp [hki, hkj]
      · rw [not_le] at h
        refine ⟨Equiv.swap c.i c.j, ?_⟩
        funext k; unfold Comparator.apply
        by_cases hki : k = c.i
        · subst hki; simp [min_eq_right h.le]
        · by_cases hkj : k = c.j
          · subst hkj; simp [hki, max_eq_left h.le]
          · simp [hki, hkj, Equiv.swap_apply_of_ne_of_ne hki hkj]
    obtain ⟨τ, hτ⟩ := h1
    obtain ⟨σ, hσ⟩ := cfold_perm cs (c.apply v)
    refine ⟨τ * σ, ?_⟩
    show cfold cs (c.apply v) = _
    rw [hσ, hτ]; rfl
theorem psort_cost (b β K base : ℕ) :
    OblivCircuit.Circuit.cost (psortC (w := w) b β K base) ≤ 2 * (2 ^ (K - β) * (K + 1) ^ 2) := by
  unfold psortC
  rw [cost_toC]
  have h1 := sort_len (N := 2 ^ K) β K 0
  have h2 : ((sortG β K 0 : List (PG (2 ^ K))).map (fun g => g.us.length)).sum ≤
      (sortG β K 0 : List (PG (2 ^ K))).length * 2 := by
    have := List.sum_le_card_nsmul ((sortG β K 0 : List (PG (2 ^ K))).map (fun g => g.us.length)) 2
      (by intro x hx; obtain ⟨g, hg, rfl⟩ := List.mem_map.1 hx; exact sort_ar β K 0 g hg)
    simpa using this
  omega
theorem psort_det (b β K base : ℕ) :
    OblivCircuit.Circuit.Deterministic (psortC (w := w) b β K base) := det_toC _ _ _ _
theorem psort_arity (b β K base : ℕ) :
    OblivCircuit.Circuit.MaxArity (psortC (w := w) b β K base) 2 :=
  arity_toC _ _ _ _ _ (sort_ar β K 0)
theorem psort_addr (b β K base : ℕ) (g : OblivCircuit.Gate (OblivCircuit.Word w))
    (hg : g ∈ psortC (w := w) b β K base) (i : Fin g.k) :
    ∃ u, u * 2 ^ β < 2 ^ K ∧ g.addr i = base + u := by
  obtain ⟨p, hp, u, hu, he⟩ := addr_toC _ _ _ _ g hg i
  exact ⟨u, by simpa using sort_words β K 0 (dvd_zero _) p hp u hu, he⟩
end SmallX.PSort
end
section
namespace PerfORAM.Circ
open OblivCircuit
variable {W : Type}
theorem gate_apply_of_not_mem (g : Gate W) (mem : ℕ → W) (ρ : Fin g.m) (a : ℕ)
    (ha : ∀ i, g.addr i ≠ a) : g.apply mem ρ a = mem a := by
  unfold Gate.apply
  have : ¬ ∃ i, g.addr i = a := fun ⟨i, hi⟩ => ha i hi
  simp only [this, dite_false]
theorem gate_apply_addr (g : Gate W) (mem : ℕ → W) (ρ : Fin g.m) (i : Fin g.k) :
    g.apply mem ρ (g.addr i) = g.f (fun j => mem (g.addr j)) ρ i := by
  unfold Gate.apply
  have h : ∃ j, g.addr j = g.addr i := ⟨i, rfl⟩
  simp only [h, dite_true]
  congr 1
  exact g.addr_inj (Classical.choose_spec h)
def renGate (g : Gate W) (f : ℕ → ℕ) (hf : Function.Injective f) : Gate W where
  k := g.k
  addr := fun i => f (g.addr i)
  addr_inj := hf.comp g.addr_inj
  m := g.m
  m_pos := g.m_pos
  f := g.f
def renC (c : Circuit W) (f : ℕ → ℕ) (hf : Function.Injective f) : Circuit W :=
  c.map fun g => renGate g f hf
def tapeRen (f : ℕ → ℕ) (hf : Function.Injective f) : (c : Circuit W) → Circuit.Tape (renC c f hf) ≃ c.Tape
  | [] => Equiv.refl _
  | g :: c => (Equiv.refl (Fin g.m)).prodCongr (tapeRen f hf c)
theorem renC_cost (c : Circuit W) (f : ℕ → ℕ) (hf : Function.Injective f) :
    (renC c f hf).cost = c.cost := by
  simp [renC, Circuit.cost, Function.comp_def, renGate]
theorem renC_length (c : Circuit W) (f : ℕ → ℕ) (hf : Function.Injective f) :
    (renC c f hf).length = c.length := by simp [renC]
theorem renC_arity {c : Circuit W} {K : ℕ} (h : c.MaxArity K) (f : ℕ → ℕ) (hf : Function.Injective f) :
    (renC c f hf).MaxArity K := by
  intro g hg; simp only [renC, List.mem_map] at hg; obtain ⟨g', hg', rfl⟩ := hg; exact h g' hg'
theorem renC_sample {c : Circuit W} {M : ℕ} (h : c.MaxSample M) (f : ℕ → ℕ) (hf : Function.Injective f) :
    (renC c f hf).MaxSample M := by
  intro g hg; simp only [renC, List.mem_map] at hg; obtain ⟨g', hg', rfl⟩ := hg; exact h g' hg'
theorem renC_det {c : Circuit W} (h : c.Deterministic) (f : ℕ → ℕ) (hf : Function.Injective f) :
    (renC c f hf).Deterministic := by
  intro g hg; simp only [renC, List.mem_map] at hg; obtain ⟨g', hg', rfl⟩ := hg; exact h g' hg'
theorem renGate_apply_img (g : Gate W) (f : ℕ → ℕ) (hf : Function.Injective f) (mem : ℕ → W)
    (ρ : Fin g.m) (b : ℕ) : (renGate g f hf).apply mem ρ (f b) = g.apply (fun b => mem (f b)) ρ b := by
  by_cases h : ∃ i, g.addr i = b
  · obtain ⟨i, rfl⟩ := h
    have e1 := gate_apply_addr (renGate g f hf) mem ρ i
    have e2 := gate_apply_addr g (fun b => mem (f b)) ρ i
    exact e1.trans e2.symm
  · rw [gate_apply_of_not_mem g _ ρ b (fun i hi => h ⟨i, hi⟩)]
    apply gate_apply_of_not_mem
    intro i hi; exact h ⟨i, hf hi⟩
theorem run_renC_img (f : ℕ → ℕ) (hf : Function.Injective f) : ∀ (c : Circuit W)
    (t : (renC c f hf).Tape) (mem : ℕ → W),
    (fun b => Circuit.run (renC c f hf) t mem (f b)) = Circuit.run c (tapeRen f hf c t) (fun b => mem (f b))
  | [], _, _ => rfl
  | g :: c, t, mem => by
      obtain ⟨ρ, t⟩ := t
      show (fun b => Circuit.run (renC c f hf) t ((renGate g f hf).apply mem ρ) (f b)) =
        Circuit.run c (tapeRen f hf c t) (g.apply (fun b => mem (f b)) ρ)
      rw [run_renC_img f hf c t]
      congr 1; funext b; exact renGate_apply_img g f hf mem ρ b
theorem run_untouched : ∀ (c : Circuit W) (t : c.Tape) (mem : ℕ → W) (a : ℕ),
    (∀ g ∈ c, ∀ i, g.addr i ≠ a) → Circuit.run c t mem a = mem a
  | [], _, _, _, _ => rfl
  | g :: c, t, mem, a, ha => by
      obtain ⟨ρ, t⟩ := t
      show Circuit.run c t (g.apply mem ρ) a = _
      rw [run_untouched c t _ a (fun g' hg' => ha g' (by simp [hg'])),
        gate_apply_of_not_mem g mem ρ a (ha g (by simp))]
theorem run_local (B : Set ℕ) : ∀ (c : Circuit W), (∀ g ∈ c, ∀ i, g.addr i ∈ B) →
    ∀ (t : c.Tape) (m1 m2 : ℕ → W), (∀ a ∈ B, m1 a = m2 a) →
      ∀ a ∈ B, Circuit.run c t m1 a = Circuit.run c t m2 a
  | [], _, _, _, _, h => h
  | g :: c, hB, t, m1, m2, h => by
      obtain ⟨ρ, t⟩ := t
      show ∀ a ∈ B, Circuit.run c t (g.apply m1 ρ) a = Circuit.run c t (g.apply m2 ρ) a
      apply run_local B c (fun g' hg' => hB g' (by simp [hg']))
      intro a ha
      by_cases hx : ∃ i, g.addr i = a
      · obtain ⟨i, rfl⟩ := hx
        rw [gate_apply_addr, gate_apply_addr]
        congr 1; funext j; exact h _ (hB g (by simp) j)
      · rw [gate_apply_of_not_mem g _ ρ a (fun i hi => hx ⟨i, hi⟩),
          gate_apply_of_not_mem g _ ρ a (fun i hi => hx ⟨i, hi⟩)]
        exact h a ha
def addrs (c : Circuit W) : Finset ℕ := (c.flatMap fun g => List.ofFn g.addr).toFinset
theorem mem_addrs {c : Circuit W} {g : Gate W} (hg : g ∈ c) (i : Fin g.k) : g.addr i ∈ addrs c := by
  simp only [addrs, List.mem_toFinset, List.mem_flatMap, List.mem_ofFn]
  exact ⟨g, hg, i, rfl⟩
theorem card_addrs_le (c : Circuit W) : (addrs c).card ≤ c.cost := by
  unfold addrs
  refine (List.toFinset_card_le _).trans ?_
  rw [List.length_flatMap]
  simp [Circuit.cost, Function.comp_def]
def cmpMap (m : ℕ) (A : Finset ℕ) (a : ℕ) : ℕ :=
  if a < m then a else if a ∈ A then m + (A.filter fun b => m ≤ b ∧ b < a).card else m + A.card + a
theorem rank_lt (m : ℕ) (A : Finset ℕ) (a : ℕ) (ha : a ∈ A) :
    (A.filter fun b => m ≤ b ∧ b < a).card < A.card :=
  Finset.card_lt_card ⟨Finset.filter_subset _ _, fun h => by
    have := h ha; simp at this⟩
theorem rank_strict (m : ℕ) (A : Finset ℕ) (a a' : ℕ) (ha : a ∈ A) (hm : m ≤ a) (h : a < a') :
    (A.filter fun b => m ≤ b ∧ b < a).card < (A.filter fun b => m ≤ b ∧ b < a').card := by
  apply Finset.card_lt_card
  refine ⟨fun x hx => ?_, fun hsub => ?_⟩
  · simp only [Finset.mem_filter] at hx ⊢; exact ⟨hx.1, hx.2.1, by omega⟩
  · have : a ∈ A.filter fun b => m ≤ b ∧ b < a := hsub (by simp [ha, hm, h])
    simp at this
theorem cmpMap_inj (m : ℕ) (A : Finset ℕ) : Function.Injective (cmpMap m A) := by
  have key : ∀ a a', a < a' → cmpMap m A a ≠ cmpMap m A a' := by
    intro a a' h
    have r1 : a ∈ A → (A.filter fun b => m ≤ b ∧ b < a).card < A.card := rank_lt m A a
    have r2 : a' ∈ A → (A.filter fun b => m ≤ b ∧ b < a').card < A.card := rank_lt m A a'
    have r3 : a ∈ A → m ≤ a → (A.filter fun b => m ≤ b ∧ b < a).card <
        (A.filter fun b => m ≤ b ∧ b < a').card := fun h3 hm => rank_strict m A a a' h3 hm h
    unfold cmpMap
    by_cases h1 : a < m <;> by_cases h2 : a' < m <;> by_cases h3 : a ∈ A <;> by_cases h4 : a' ∈ A <;>
      simp only [h1, h2, h3, h4, if_true, if_false, true_implies, false_implies, not_lt] at r1 r2 r3 ⊢ <;>
      omega
  intro a a' h
  rcases lt_trichotomy a a' with h' | h' | h'
  · exact absurd h (key a a' h')
  · exact h'
  · exact absurd h.symm (key a' a h')
def cmpC (c : Circuit W) (m : ℕ) : Circuit W := renC c (cmpMap m (addrs c)) (cmpMap_inj m _)
theorem cmpC_cost (c : Circuit W) (m : ℕ) : (cmpC c m).cost = c.cost := renC_cost _ _ _
theorem cmpC_length (c : Circuit W) (m : ℕ) : (cmpC c m).length = c.length := renC_length _ _ _
theorem cmpC_addr_lt (c : Circuit W) (m : ℕ) : ∀ g ∈ cmpC c m, ∀ i, g.addr i < m + c.cost := by
  intro g hg i
  simp only [cmpC, renC, List.mem_map] at hg
  obtain ⟨g', hg', rfl⟩ := hg
  show cmpMap m (addrs c) (g'.addr i) < _
  unfold cmpMap
  have hA := mem_addrs hg' i
  have := card_addrs_le c
  split_ifs with h
  · omega
  · have := rank_lt m _ _ hA; omega
theorem cmpC_spec (c : Circuit W) (m : ℕ) (z : W) (t : (cmpC c m).Tape) (mem : ℕ → W)
    (hz : ∀ a, m ≤ a → a < m + c.cost → mem a = z) (a : ℕ) (ha : a < m) :
    Circuit.run (cmpC c m) t mem a =
      Circuit.run c (tapeRen _ _ c t) (fun b => if b < m then mem b else z) a := by
  have h1 := congrFun (run_renC_img (cmpMap m (addrs c)) (cmpMap_inj m _) c t mem) a
  have hfa : cmpMap m (addrs c) a = a := by simp [cmpMap, ha]
  simp only [hfa] at h1
  refine h1.trans ?_
  apply run_local ({b | b < m} ∪ ↑(addrs c)) c (fun g hg i => Or.inr (mem_addrs hg i))
  · intro b hb
    by_cases hbm : b < m
    · simp [cmpMap, hbm]
    · have hbA : b ∈ addrs c := by
        rcases hb with hb | hb
        · exact absurd hb hbm
        · exact hb
      rw [if_neg hbm]
      apply hz
      · simp [cmpMap, hbm, hbA]
      · simp only [cmpMap, if_neg hbm, if_pos hbA]
        have := rank_lt m _ _ hbA; have := card_addrs_le c; omega
  · exact Or.inl ha
end PerfORAM.Circ
end
section
namespace PerfORAM.Circ
open OblivCircuit
variable {W : Type}
def tapeAppend : (c₁ c₂ : Circuit W) → Circuit.Tape (c₁ ++ c₂) ≃ c₁.Tape × c₂.Tape
  | [], c₂ => (Equiv.punitProd _).symm
  | g :: c₁, c₂ =>
      ((Equiv.refl (Fin g.m)).prodCongr (tapeAppend c₁ c₂)).trans (Equiv.prodAssoc _ _ _).symm
theorem run_append : (c₁ c₂ : Circuit W) → (t : Circuit.Tape (c₁ ++ c₂)) → (mem : ℕ → W) →
    Circuit.run (c₁ ++ c₂) t mem =
      Circuit.run c₂ (tapeAppend c₁ c₂ t).2 (Circuit.run c₁ (tapeAppend c₁ c₂ t).1 mem)
  | [], c₂, t, mem => rfl
  | g :: c₁, c₂, t, mem => by
      show Circuit.run (c₁ ++ c₂) t.2 (g.apply mem t.1) = _
      rw [run_append c₁ c₂ t.2]
      rfl
theorem cost_append (c₁ c₂ : Circuit W) : Circuit.cost (c₁ ++ c₂) = c₁.cost + c₂.cost := by
  simp [Circuit.cost]
def setGate (a : ℕ) (v : W) : Gate W where
  k := 1
  addr := fun _ => a
  addr_inj := fun i j _ => Subsingleton.elim i j
  m := 1
  m_pos := Nat.one_pos
  f := fun _ _ _ => v
theorem setGate_apply (a : ℕ) (v : W) (mem : ℕ → W) (ρ : Fin (setGate a v).m) :
    (setGate a v).apply mem ρ = Function.update mem a v := by
  funext b
  by_cases h : b = a
  · subst h; rw [Function.update_self]
    exact gate_apply_addr (setGate b v) mem ρ ⟨0, Nat.one_pos⟩
  · rw [Function.update_of_ne h]
    exact gate_apply_of_not_mem _ _ _ _ (fun _ h' => h h'.symm)
def fillC (lo len : ℕ) (z : W) : Circuit W := (List.range len).map fun i => setGate (lo + i) z
theorem fillC_cost (lo len : ℕ) (z : W) : (fillC lo len z).cost = len := by
  simp [fillC, Circuit.cost, setGate, Function.comp_def]
theorem fillC_det (lo len : ℕ) (z : W) : (fillC lo len z).Deterministic := by
  intro g hg; simp only [fillC, List.mem_map] at hg; obtain ⟨i, -, rfl⟩ := hg; rfl
theorem fillC_arity (lo len : ℕ) (z : W) : (fillC lo len z).MaxArity 1 := by
  intro g hg; simp only [fillC, List.mem_map] at hg; obtain ⟨i, -, rfl⟩ := hg; exact le_rfl
theorem fillC_addr (lo len : ℕ) (z : W) : ∀ g ∈ fillC lo len z, ∀ i, lo ≤ g.addr i ∧ g.addr i < lo + len := by
  intro g hg i; simp only [fillC, List.mem_map, List.mem_range] at hg; obtain ⟨j, hj, rfl⟩ := hg
  simp [setGate]; omega
theorem run_fillC (lo z) : ∀ (len : ℕ) (t : (fillC lo len z).Tape) (mem : ℕ → W),
    Circuit.run (fillC lo len z) t mem = fun a => if lo ≤ a ∧ a < lo + len then z else mem a := by
  intro len
  induction len with
  | zero => intro t mem; funext a; simp only [fillC, List.range_zero, List.map_nil]; rw [if_neg (by omega)]; rfl
  | succ len ih =>
    intro t mem
    have hsplit : fillC lo (len + 1) z = fillC lo len z ++ [setGate (lo + len) z] := by
      simp [fillC, List.range_succ]
    revert t; rw [hsplit]; intro t
    rw [run_append, ih]
    obtain ⟨ρ, u⟩ := (tapeAppend (fillC lo len z) [setGate (lo + len) z] t).2
    show (setGate (lo + len) z).apply _ ρ = _
    rw [setGate_apply]
    funext a
    by_cases ha : a = lo + len
    · subst ha; rw [Function.update_self, if_pos (by omega)]
    · rw [Function.update_of_ne ha]
      by_cases h : lo ≤ a ∧ a < lo + len
      · rw [if_pos h, if_pos (by omega)]
      · rw [if_neg h, if_neg (by omega)]
end PerfORAM.Circ
namespace PerfORAM
open OblivCircuit Circ
def writeRecs {w s n : ℕ} (mem : ℕ → Word w) (S : ℕ) (y : Fin n → Rec w s) : ℕ → Word w :=
  fun a => if h : S ≤ a ∧ a < S + s * n then
    have hs : 0 < s := Nat.pos_of_ne_zero (by rintro rfl; simp at h; omega)
    y ⟨(a - S) / s, (Nat.div_lt_iff_lt_mul hs).2 (by rw [Nat.mul_comm]; omega)⟩ ⟨(a - S) % s, Nat.mod_lt _ hs⟩
  else mem a
end PerfORAM
namespace PerfORAM
open OblivCircuit Circ
instance tapeNe {W : Type} : (c : Circuit W) → Nonempty c.Tape
  | [] => ⟨PUnit.unit⟩
  | g :: c => ⟨(⟨0, g.m_pos⟩, (tapeNe c).some)⟩
theorem uniform_map_fst {A B : Type} [Fintype A] [Nonempty A] [Fintype B] [Nonempty B] :
    (PMF.uniformOfFintype (A × B)).map Prod.fst = PMF.uniformOfFintype A := by
  classical
  ext a
  rw [PMF.map_apply, tsum_fintype, Fintype.sum_prod_type]
  simp only [PMF.uniformOfFintype_apply, Fintype.card_prod]
  rw [Finset.sum_eq_single a]
  · simp only [if_true, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, Nat.cast_mul]
    rw [ENNReal.mul_inv (Or.inr (ENNReal.natCast_ne_top _)) (Or.inl (ENNReal.natCast_ne_top _))]
    rw [mul_comm, mul_assoc, ENNReal.inv_mul_cancel (by exact_mod_cast Fintype.card_ne_zero)
      (ENNReal.natCast_ne_top _), mul_one]
  · intro b _ hb; simp [Ne.symm hb]
  · simp
theorem map_uniform_equiv {A B C : Type} [Fintype A] [Nonempty A] [Fintype B] [Nonempty B]
    (e : A ≃ B) (F : B → C) :
    (PMF.uniformOfFintype A).map (F ∘ e) = (PMF.uniformOfFintype B).map F := by
  classical
  rw [← PMF.map_comp]
  congr 1
  ext b
  rw [PMF.map_apply, tsum_fintype, Finset.sum_eq_single (e.symm b)]
  · simp [Fintype.card_congr e]
  · intro a _ ha
    have : b ≠ e a := fun h => ha (by rw [h]; simp)
    simp [this]
  · simp
theorem readRecs_view_load {w s n S : ℕ} (hs : 0 < s) (mem : ℕ → Word w) :
    (fun b => if b < s * n then mem (b + S) else Word.zero w) = loadRecs (readRecs w s n S mem) := by
  funext b
  unfold loadRecs readRecs
  by_cases hb : b < s * n
  · rw [if_pos hb, dif_pos hb]
    congr 1
    have := Nat.div_add_mod b s
    simp only; omega
  · rw [if_neg hb, dif_neg hb]
end PerfORAM
end
section
namespace PerfORAM
open ENNReal
theorem map_uniform_const_fiber {X Y : Type*} [DecidableEq Y] (Sx : Finset X) (hx : Sx.Nonempty)
    (g : X → Y) (Sy : Finset Y) (hy : Sy.Nonempty) (c : ℕ)
    (himg : ∀ x ∈ Sx, g x ∈ Sy) (hfib : ∀ y ∈ Sy, (Sx.filter (fun x => g x = y)).card = c) :
    (PMF.uniformOfFinset Sx hx).map g = PMF.uniformOfFinset Sy hy := by
  classical
  have hcard : Sx.card = Sy.card * c := by
    rw [Finset.card_eq_sum_card_fiberwise himg]
    rw [Finset.sum_congr rfl hfib]; simp [mul_comm]
  have hc : 0 < c := by
    rcases Nat.eq_zero_or_pos c with h | h
    · rw [h, mul_zero] at hcard; exact absurd (Finset.card_pos.mpr hx) (by omega)
    · exact h
  ext y
  rw [PMF.map_apply, PMF.uniformOfFinset_apply]
  rw [tsum_eq_sum (s := Sx) (by intro x hx'; simp [PMF.uniformOfFinset_apply, hx'])]
  rw [Finset.sum_congr rfl (g := fun x => if g x = y then (Sx.card : ℝ≥0∞)⁻¹ else 0) (by
    intro x hx'
    rw [PMF.uniformOfFinset_apply]
    by_cases h : g x = y
    · simp [h, hx']
    · simp [h, Ne.symm h])]
  rw [← Finset.sum_filter]
  rw [Finset.sum_const, nsmul_eq_mul]
  by_cases hyS : y ∈ Sy
  · rw [if_pos hyS, hfib y hyS, hcard]
    have hc' : (c : ℝ≥0∞) ≠ 0 := by exact_mod_cast hc.ne'
    have hc'' : (c : ℝ≥0∞) ≠ ⊤ := ENNReal.natCast_ne_top c
    rw [Nat.cast_mul, ENNReal.mul_inv (Or.inl (by exact_mod_cast (Finset.card_pos.mpr hy).ne'))
      (Or.inl (ENNReal.natCast_ne_top _))]
    rw [mul_comm, mul_assoc, ENNReal.inv_mul_cancel hc' hc'', mul_one]
  · rw [if_neg hyS]
    have : Sx.filter (fun x => g x = y) = ∅ := by
      ext x; simp only [Finset.mem_filter, Finset.notMem_empty, iff_false, not_and]
      intro hx' h; exact hyS (h ▸ himg x hx')
    rw [this]; simp
theorem uniform_product {A B : Type*} (s : Finset A) (t : Finset B) (hs : s.Nonempty)
    (ht : t.Nonempty) :
    PMF.uniformOfFinset (s ×ˢ t) (hs.product ht) =
      (PMF.uniformOfFinset s hs).bind fun a => (PMF.uniformOfFinset t ht).map fun b => (a, b) := by
  classical
  ext ⟨a, b⟩
  rw [PMF.bind_apply, tsum_eq_single a]
  · rw [PMF.map_apply, tsum_eq_single b]
    · simp only [PMF.uniformOfFinset_apply, Finset.mem_product, Finset.card_product, if_true]
      by_cases ha : a ∈ s <;> by_cases hb : b ∈ t <;> simp [ha, hb, ENNReal.mul_inv]
    · intro b' hb'; simp [Ne.symm hb']
  · intro a' ha'
    rw [PMF.map_apply]
    have : ∀ b', ((a, b) = (a', b')) = False := by
      intro b'; simp [Ne.symm ha']
    simp [this]
end PerfORAM
end
section
namespace PerfORAM.MP
open OblivCircuit Finset PerfORAM.Circ
variable {w : ℕ}
def wn (w a : ℕ) : Word w := ⟨a % 2 ^ w, Nat.mod_lt _ (Nat.two_pow_pos w)⟩
def bw (w : ℕ) (b : Bool) : Word w := wn w (if b then 1 else 0)
def markGate (s S Z n1 i k : ℕ) (hZ : Z < S) : Gate (Word w) where
  k := 2
  addr := ![Z, S + s * i]
  addr_inj := by
    intro a b h
    fin_cases a <;> fin_cases b <;> simp_all <;> omega
  m := k + 1
  m_pos := Nat.succ_pos k
  f v ρ := ![wn w ((v 0).val + if ρ.val + (v 0).val < n1 then 1 else 0),
    bw w (decide (ρ.val + (v 0).val < n1))]
def markL (s S Z n1 : ℕ) (hZ : Z < S) : ℕ → ℕ → Circuit (Word w)
  | _, 0 => []
  | i, k + 1 => markGate s S Z n1 i k hZ :: markL s S Z n1 hZ (i + 1) k
def bitsV (s S Z n1 : ℕ) (hZ : Z < S) : (i k c : ℕ) → (markL (w := w) s S Z n1 hZ i k).Tape → Fin k → Bool
  | _, 0, _, _ => Fin.elim0
  | i, k + 1, c, t => Fin.cons (decide (t.1.val + c < n1))
      (bitsV s S Z n1 hZ (i + 1) k (c + if t.1.val + c < n1 then 1 else 0) t.2)
def cntT {k : ℕ} (B : Fin k → Bool) : ℕ := #{j | B j = true}
theorem cntT_cons {k : ℕ} (b : Bool) (B : Fin k → Bool) :
    cntT (Fin.cons b B : Fin (k + 1) → Bool) = (if b then 1 else 0) + cntT B := by
  unfold cntT
  rw [Fin.card_filter_univ_succ']
  simp
theorem cons_eq_iff {k : ℕ} (b : Bool) (B C : Fin (k + 1) → Bool) (B' : Fin k → Bool)
    (hC : C = Fin.cons b B') : C = B ↔ b = B 0 ∧ B' = Fin.tail B := by
  subst hC
  constructor
  · rintro rfl; simp [Fin.tail]
  · rintro ⟨h1, h2⟩; rw [h1, h2, Fin.cons_self_tail]
theorem fib (s S Z n1 : ℕ) (hZ : Z < S) : ∀ (k i c : ℕ), n1 - c ≤ k → ∀ B : Fin k → Bool,
    #{t | bitsV (w := w) s S Z n1 hZ i k c t = B} =
      if cntT B = n1 - c then (n1 - c).factorial * (k - (n1 - c)).factorial else 0
  | 0, i, c, hk, B => by
    have hB : cntT B = 0 := by simp [cntT]
    have : n1 - c = 0 := by omega
    rw [hB, this, if_pos rfl]
    simp only [Nat.factorial_zero, Nat.sub_zero, mul_one]
    rw [Finset.card_eq_one]
    refine ⟨PUnit.unit, ?_⟩
    ext t; simp only [mem_filter, mem_univ, true_and, mem_singleton]
    constructor
    · intro _; show (t : PUnit) ∈ ({PUnit.unit} : Finset PUnit); exact Finset.mem_singleton.2 rfl
    · intro _; funext j; exact j.elim0
  | k + 1, i, c, hk, B => by
    classical
    set r := n1 - c with hr
    have hsplit : #{t | bitsV (w := w) s S Z n1 hZ i (k + 1) c t = B} =
        #{ρ : Fin (k + 1) | decide (ρ.val + c < n1) = B 0} *
        #{t | bitsV (w := w) s S Z n1 hZ (i + 1) k (c + if B 0 then 1 else 0) t = Fin.tail B} := by
      rw [← Finset.card_product]
      apply Finset.card_bij (fun t _ => (t.1, t.2))
      · intro t ht
        simp only [mem_filter, mem_univ, true_and] at ht
        change Fin.cons _ _ = B at ht
        rw [cons_eq_iff _ _ _ _ rfl] at ht
        refine Finset.mem_product.2 ⟨Finset.mem_filter.2 ⟨mem_univ _, ht.1⟩,
          Finset.mem_filter.2 ⟨mem_univ _, ?_⟩⟩
        have e : (if t.1.val + c < n1 then 1 else 0) = (if B 0 then 1 else 0) := by
          rw [← ht.1]; simp
        rw [← e]; exact ht.2
      · intro a _ b _ h; exact h
      · intro p hp
        simp only [mem_product, mem_filter, mem_univ, true_and] at hp
        refine ⟨((p.1 : Fin (markGate (w := w) s S Z n1 i k hZ).m), p.2), ?_, rfl⟩
        apply Finset.mem_filter.2; refine ⟨mem_univ _, ?_⟩
        show Fin.cons _ _ = B
        rw [cons_eq_iff _ _ _ _ rfl]
        refine ⟨hp.1, ?_⟩
        have e : (if p.1.val + c < n1 then 1 else 0) = (if B 0 then 1 else 0) := by
          rw [← hp.1]; simp
        rw [e]; exact hp.2
    rw [hsplit]
    have hBc : cntT B = (if B 0 then 1 else 0) + cntT (Fin.tail B) := by
      conv_lhs => rw [← Fin.cons_self_tail B]
      exact cntT_cons _ _
    have hlt : #{ρ : Fin (k + 1) | ρ.val < r} = r := by
      have := Fin.card_filter_val_lt (n := k + 1) (m := r)
      rw [this]; omega
    cases hb : B 0
    ·
      have hcnt : #{ρ : Fin (k + 1) | decide (ρ.val + c < n1) = false} = k + 1 - r := by
        have e : ∀ ρ : Fin (k + 1), (decide (ρ.val + c < n1) = false) ↔ ¬ (ρ.val < r) := by
          intro ρ; simp only [decide_eq_false_iff_not]; omega
        simp_rw [e]
        rw [Finset.filter_not, Finset.card_sdiff_of_subset (Finset.filter_subset _ _), hlt]
        simp
      rw [hcnt]
      simp only [hb, if_false, Bool.false_eq_true, Nat.add_zero, zero_add] at hBc ⊢
      by_cases hrk : r = k + 1
      · rw [hrk, Nat.sub_self, zero_mul]
        split_ifs with h
        · exfalso
          have : cntT (Fin.tail B) ≤ k := by
            unfold cntT; exact (Finset.card_filter_le _ _).trans (by simp)
          omega
        · rfl
      · rw [fib s S Z n1 hZ k (i + 1) c (by omega) (Fin.tail B), hBc]
        split_ifs with h
        · have e1 : k + 1 - r = (k - r) + 1 := by omega
          simp only [← hr, e1, Nat.sub_zero, Nat.factorial_succ]; ring
        · simp
    ·
      have hcnt : #{ρ : Fin (k + 1) | decide (ρ.val + c < n1) = true} = r := by
        have e : ∀ ρ : Fin (k + 1), (decide (ρ.val + c < n1) = true) ↔ ρ.val < r := by
          intro ρ; simp only [decide_eq_true_eq]; omega
        simp_rw [e]; exact hlt
      rw [hcnt]
      simp only [hb, if_true] at hBc ⊢
      by_cases hr0 : r = 0
      · rw [hr0, zero_mul]; split_ifs with h
        · omega
        · rfl
      · have hr' : n1 - (c + 1) = r - 1 := by omega
        rw [fib s S Z n1 hZ k (i + 1) (c + 1) (by omega) (Fin.tail B), hr', hBc]
        split_ifs with h1 h2 h2
        · rw [show k - (r - 1) = k + 1 - r by omega]
          conv_rhs => rw [show r = (r - 1) + 1 by omega, Nat.factorial_succ]
          rw [show r - 1 + 1 = r by omega]; ring
        · omega
        · omega
        · simp
end PerfORAM.MP
end
section
namespace OptShuffleAux
open OblivCircuit
variable {W : Type}
def tapeAppend : (c₁ c₂ : Circuit W) → Circuit.Tape (c₁ ++ c₂) ≃ c₁.Tape × c₂.Tape
  | [], c₂ => (Equiv.punitProd _).symm
  | g :: c₁, c₂ =>
      ((Equiv.refl (Fin g.m)).prodCongr (tapeAppend c₁ c₂)).trans
        (Equiv.prodAssoc _ _ _).symm
theorem run_append : (c₁ c₂ : Circuit W) → (t : Circuit.Tape (c₁ ++ c₂)) → (mem : ℕ → W) →
    Circuit.run (c₁ ++ c₂) t mem =
      Circuit.run c₂ (tapeAppend c₁ c₂ t).2 (Circuit.run c₁ (tapeAppend c₁ c₂ t).1 mem)
  | [], c₂, t, mem => rfl
  | g :: c₁, c₂, t, mem => by
      show Circuit.run (c₁ ++ c₂) t.2 (g.apply mem t.1) = _
      rw [run_append c₁ c₂ t.2]
      rfl
theorem cost_append (c₁ c₂ : Circuit W) : Circuit.cost (c₁ ++ c₂) = c₁.cost + c₂.cost := by
  simp [Circuit.cost]
theorem cost_cons (g : Gate W) (c : Circuit W) : Circuit.cost (g :: c) = g.k + c.cost := by
  simp [Circuit.cost]
theorem cost_nil : Circuit.cost ([] : Circuit W) = 0 := rfl
theorem maxArity_append {c₁ c₂ : Circuit W} {K : ℕ} (h₁ : c₁.MaxArity K) (h₂ : c₂.MaxArity K) :
    Circuit.MaxArity (c₁ ++ c₂) K := by
  intro g hg
  rcases List.mem_append.1 hg with h | h
  exacts [h₁ g h, h₂ g h]
theorem maxSample_append {c₁ c₂ : Circuit W} {M : ℕ} (h₁ : c₁.MaxSample M)
    (h₂ : c₂.MaxSample M) : Circuit.MaxSample (c₁ ++ c₂) M := by
  intro g hg
  rcases List.mem_append.1 hg with h | h
  exacts [h₁ g h, h₂ g h]
theorem maxArity_cons {g : Gate W} {c : Circuit W} {K : ℕ} (hg : g.k ≤ K) (h : c.MaxArity K) :
    Circuit.MaxArity (g :: c) K := by
  intro g' hg'
  rcases List.mem_cons.1 hg' with rfl | h'
  exacts [hg, h g' h']
theorem maxSample_cons {g : Gate W} {c : Circuit W} {M : ℕ} (hg : g.m ≤ M) (h : c.MaxSample M) :
    Circuit.MaxSample (g :: c) M := by
  intro g' hg'
  rcases List.mem_cons.1 hg' with rfl | h'
  exacts [hg, h g' h']
theorem maxSample_of_det {c : Circuit W} {M : ℕ} (hM : 1 ≤ M) (h : c.Deterministic) :
    c.MaxSample M := fun g hg => (h g hg).symm ▸ hM
theorem Gate.apply_of_not_mem (g : Gate W) (mem : ℕ → W) (ρ : Fin g.m) (a : ℕ)
    (ha : ∀ i, g.addr i ≠ a) : g.apply mem ρ a = mem a := by
  unfold Gate.apply
  have : ¬ ∃ i, g.addr i = a := fun ⟨i, hi⟩ => ha i hi
  simp only [this, dite_false]
theorem Gate.apply_addr (g : Gate W) (mem : ℕ → W) (ρ : Fin g.m) (i : Fin g.k) :
    g.apply mem ρ (g.addr i) = g.f (fun j => mem (g.addr j)) ρ i := by
  unfold Gate.apply
  have h : ∃ j, g.addr j = g.addr i := ⟨i, rfl⟩
  simp only [h, dite_true]
  congr 1
  exact g.addr_inj (Classical.choose_spec h)
theorem uprob_eq {Ω : Type*} [Fintype Ω] (E : Ω → Prop) [DecidablePred E] :
    uprob E = ((Finset.univ.filter E).card : ℝ) / (Fintype.card Ω : ℝ) := by
  unfold uprob
  congr
end OptShuffleAux
end
section
namespace OptShuffleAux
open OblivCircuit Finset
def cnt {n : ℕ} (B : Fin n → Bool) : ℕ := (univ.filter fun i => B i = true).card
theorem cnt_comp_perm {n : ℕ} (m : Fin n → Bool) (τ : Equiv.Perm (Fin n)) :
    cnt (m ∘ τ) = cnt m := by
  unfold cnt
  refine Finset.card_bij (fun i _ => τ i) ?_ ?_ ?_
  · intro a ha; simpa using ha
  · intro a _ b _ h; exact τ.injective h
  · intro b hb
    refine ⟨τ.symm b, ?_, by simp⟩
    simpa using hb
theorem uprob_comp_of_fiber {Ω : Type*} [Fintype Ω] {n : ℕ} {α : Type*}
    (Θ : Ω → Equiv.Perm (Fin n)) (K : ℕ) (hK0 : 0 < K)
    (hK : ∀ τ, (univ.filter fun ω => Θ ω = τ).card = K) (x y : Fin n → α) :
    uprob (fun ω => x ∘ Θ ω = y) = uprob (fun τ : Equiv.Perm (Fin n) => x ∘ τ = y) := by
  classical
  rw [uprob_eq, uprob_eq]
  have h1 : (univ.filter fun ω => x ∘ Θ ω = y).card =
      K * (univ.filter fun τ : Equiv.Perm (Fin n) => x ∘ τ = y).card := by
    rw [card_eq_sum_card_fiberwise (f := Θ) (t := univ.filter fun τ => x ∘ τ = y)
      (by intro ω hω; simpa using hω)]
    rw [mul_comm, ← smul_eq_mul, ← sum_const]
    refine sum_congr rfl fun τ hτ => ?_
    rw [filter_filter, ← hK τ]
    congr 1
    ext ω
    simp only [mem_filter, mem_univ, true_and] at hτ ⊢
    constructor
    · exact fun h => h.2
    · intro h; exact ⟨h ▸ hτ, h⟩
  have h2 : Fintype.card Ω = K * Fintype.card (Equiv.Perm (Fin n)) := by
    rw [← card_univ, card_eq_sum_card_fiberwise (f := Θ) (t := univ) (by simp)]
    rw [mul_comm, ← smul_eq_mul, ← card_univ, ← sum_const]
    refine sum_congr rfl fun τ _ => ?_
    rw [← hK τ]
  rw [h1, h2]
  have hp : (0 : ℝ) < Fintype.card (Equiv.Perm (Fin n)) := by
    exact_mod_cast Fintype.card_pos
  have hK' : (0 : ℝ) < K := by exact_mod_cast hK0
  push_cast
  field_simp
theorem fiber_card {n : ℕ} {P T : Type*} [Fintype P] [Fintype T] (m : Fin n → Bool)
    (β : P → Equiv.Perm (Fin n)) (hβinj : Function.Injective β) (hβm : ∀ p, m ∘ β p = m)
    (hβsurj : ∀ ρ : Equiv.Perm (Fin n), m ∘ ρ = m → ∃ p, β p = ρ)
    (A : T → Fin n → Bool) (σ : (Fin n → Bool) → Equiv.Perm (Fin n))
    (hσ : ∀ t, m ∘ σ (A t) = A t)
    (K : ℕ) (hA : ∀ B, cnt B = cnt m → (univ.filter fun t => A t = B).card = K)
    (τ : Equiv.Perm (Fin n)) :
    (univ.filter fun q : P × T => β q.1 * σ (A q.2) = τ).card = K := by
  classical
  rw [← hA (m ∘ τ) (cnt_comp_perm m τ)]
  refine Finset.card_bij (fun q _ => q.2) ?_ ?_ ?_
  · intro q hq
    simp only [mem_filter, mem_univ, true_and] at hq ⊢
    funext i
    rw [← hq]
    simp only [Function.comp, Equiv.Perm.mul_apply]
    have h1 := congrFun (hβm q.1) (σ (A q.2) i)
    simp only [Function.comp] at h1
    rw [h1]
    exact (congrFun (hσ q.2) i).symm
  · intro q₁ h₁ q₂ h₂ h
    simp only [mem_filter, mem_univ, true_and] at h₁ h₂
    have e₁ : β q₁.1 = τ * (σ (A q₁.2))⁻¹ := eq_mul_inv_of_mul_eq h₁
    have e₂ : β q₂.1 = τ * (σ (A q₂.2))⁻¹ := eq_mul_inv_of_mul_eq h₂
    rw [h] at e₁
    exact Prod.ext (hβinj (e₁.trans e₂.symm)) h
  · intro t ht
    simp only [mem_filter, mem_univ, true_and] at ht
    have hρ : m ∘ ⇑(τ * (σ (A t))⁻¹) = m := by
      funext i
      simp only [Function.comp, Equiv.Perm.mul_apply]
      have h1 := congrFun ht ((σ (A t))⁻¹ i)
      simp only [Function.comp] at h1
      rw [← h1]
      have h2 := congrFun (hσ t) ((σ (A t))⁻¹ i)
      simp only [Function.comp] at h2
      rw [← h2]; simp
    obtain ⟨p, hp⟩ := hβsurj _ hρ
    refine ⟨(p, t), ?_, rfl⟩
    simp [hp]
end OptShuffleAux
end
section
namespace OptShuffleAux
open OblivCircuit Finset
def wnat (w k : ℕ) : Word w := ⟨k % 2 ^ w, Nat.mod_lt _ (Nat.two_pow_pos w)⟩
theorem wnat_val {w k : ℕ} (h : k < 2 ^ w) : (wnat w k).val = k := Nat.mod_eq_of_lt h
def bitw (w : ℕ) (b : Bool) : Word w :=
  if b then ⟨1 % 2 ^ w, Nat.mod_lt _ (Nat.two_pow_pos w)⟩ else Word.zero w
theorem cnt_eq_sum {n : ℕ} (B : Fin n → Bool) : cnt B = ∑ i, if B i = true then 1 else 0 := by
  unfold cnt; rw [card_filter]
theorem cnt_cons {k : ℕ} (b : Bool) (B : Fin k → Bool) :
    cnt (Fin.cons b B : Fin (k + 1) → Bool) = (if b = true then 1 else 0) + cnt B := by
  rw [cnt_eq_sum, cnt_eq_sum, Fin.sum_univ_succ]
  simp
theorem cnt_le {n : ℕ} (B : Fin n → Bool) : cnt B ≤ n := by
  unfold cnt
  exact (card_filter_le _ _).trans (by simp)
theorem cnt_tail {k : ℕ} (B : Fin (k + 1) → Bool) :
    cnt B = (if B 0 = true then 1 else 0) + cnt (Fin.tail B) := by
  conv_lhs => rw [← Fin.cons_self_tail B]
  exact cnt_cons _ _
theorem two_inj {a b : ℕ} (h : a ≠ b) : Function.Injective (![a, b] : Fin 2 → ℕ) := by
  intro i j hij
  fin_cases i <;> fin_cases j <;> simp_all [eq_comm]
def sampGate (w C a k : ℕ) (h : C ≠ a) : Gate (Word w) where
  k := 2
  addr := ![C, a]
  addr_inj := two_inj h
  m := k + 1
  m_pos := Nat.succ_pos k
  f := fun v ρ => ![wnat w ((v 0).val - if ρ.val < (v 0).val then 1 else 0),
    bitw w (decide (ρ.val < (v 0).val))]
def sampC (w C base : ℕ) : (k j : ℕ) → base + j + k ≤ C → Circuit (Word w)
  | 0, _, _ => []
  | k + 1, j, h => sampGate w C (base + j) k (by omega) :: sampC w C base k (j + 1) (by omega)
def samp (w C base : ℕ) : (k j : ℕ) → (h : base + j + k ≤ C) → (sampC w C base k j h).Tape →
    ℕ → Fin k → Bool
  | 0, _, _, _, _ => Fin.elim0
  | k + 1, j, h, t, r =>
      Fin.cons (decide (t.1.val < r))
        (samp w C base k (j + 1) (by omega) t.2 (if t.1.val < r then r - 1 else r))
theorem sampC_cost (w C base : ℕ) : ∀ k j h, (sampC w C base k j h).cost = 2 * k
  | 0, _, _ => rfl
  | k + 1, j, h => by
      rw [sampC, cost_cons, sampC_cost w C base k (j + 1)]
      simp only [sampGate]; ring
theorem sampC_arity (w C base : ℕ) : ∀ k j h, (sampC w C base k j h).MaxArity 2
  | 0, _, _ => fun g hg => by simp [sampC] at hg
  | k + 1, j, h => maxArity_cons (by simp [sampGate]) (sampC_arity w C base k (j + 1) _)
theorem sampC_sample (w C base : ℕ) : ∀ k j h, (sampC w C base k j h).MaxSample k
  | 0, _, _ => fun g hg => by simp [sampC] at hg
  | k + 1, j, h => maxSample_cons (by simp [sampGate])
      (fun g hg => (sampC_sample w C base k (j + 1) _ g hg).trans (Nat.le_succ k))
theorem cnt_samp (w C base : ℕ) : ∀ k j h t r, r ≤ k → cnt (samp w C base k j h t r) = r
  | 0, _, _, _, r, hr => by
      have : r = 0 := by omega
      subst this; unfold cnt; simp
  | k + 1, j, h, t, r, hr => by
      rw [samp, cnt_cons]
      by_cases hρ : t.1.val < r
      · simp only [hρ, decide_true, if_true]
        rw [cnt_samp w C base k (j + 1) _ _ _ (by omega)]; omega
      · simp only [hρ, decide_false, if_false, Bool.false_eq_true]
        have : t.1.val < k + 1 := t.1.isLt
        rw [cnt_samp w C base k (j + 1) _ _ _ (by omega)]; omega
theorem card_fin_lt (k r : ℕ) (hr : r ≤ k) :
    (univ.filter fun ρ : Fin k => ρ.val < r).card = r := by
  have : (univ.filter fun ρ : Fin k => ρ.val < r) = (univ : Finset (Fin r)).map
      (Fin.castLEEmb hr) := by
    ext ρ
    simp only [mem_filter, mem_univ, true_and, mem_map, Fin.castLEEmb_apply]
    constructor
    · intro h; exact ⟨⟨ρ.val, h⟩, rfl⟩
    · rintro ⟨i, rfl⟩; simp
  rw [this, card_map, card_univ, Fintype.card_fin]
theorem card_fin_ge (k r : ℕ) (hr : r ≤ k) :
    (univ.filter fun ρ : Fin k => ¬ ρ.val < r).card = k - r := by
  have h := card_filter_add_card_filter_not (s := (univ : Finset (Fin k)))
    (fun ρ : Fin k => ρ.val < r)
  rw [card_fin_lt k r hr, card_univ, Fintype.card_fin] at h
  omega
theorem card_filter_prod {α β : Type*} [Fintype α] [Fintype β] (P : α × β → Prop)
    [DecidablePred P] :
    (univ.filter P).card = ∑ a, (univ.filter fun b => P (a, b)).card := by
  classical
  rw [card_eq_sum_card_fiberwise (f := Prod.fst) (t := univ) (by simp)]
  refine sum_congr rfl fun a _ => ?_
  refine Finset.card_bij (fun q _ => q.2) ?_ ?_ ?_
  · intro q hq; simp only [mem_filter, mem_univ, true_and] at hq ⊢; rw [← hq.2]; exact hq.1
  · intro q₁ h₁ q₂ h₂ h
    simp only [mem_filter, mem_univ, true_and] at h₁ h₂
    exact Prod.ext (h₁.2.trans h₂.2.symm) h
  · intro b hb
    simp only [mem_filter, mem_univ, true_and] at hb
    exact ⟨(a, b), by simp [hb], rfl⟩
theorem card_samp (w C base : ℕ) : ∀ k j h r (B : Fin k → Bool), cnt B = r →
    (univ.filter fun t => samp w C base k j h t r = B).card = r.factorial * (k - r).factorial
  | 0, j, h, r, B, hB => by
      have : r = 0 := by have := cnt_le B; omega
      subst this
      simp only [Nat.factorial_zero, Nat.sub_zero, mul_one]
      have hall : ∀ t, samp w C base 0 j h t 0 = B := fun t => funext fun i => i.elim0
      rw [Finset.filter_true_of_mem (fun t _ => hall t)]
      rfl
  | k + 1, j, h, r, B, hB => by
      classical
      have key : ∀ t : (sampC w C base (k + 1) j h).Tape,
          (samp w C base (k + 1) j h t r = B ↔
            decide (t.1.val < r) = B 0 ∧
              samp w C base k (j + 1) (by omega) t.2 (if t.1.val < r then r - 1 else r) =
                Fin.tail B) := by
        intro t
        rw [samp]
        constructor
        · intro e; rw [← e]; exact ⟨rfl, rfl⟩
        · rintro ⟨e1, e2⟩; rw [e1, e2]; exact Fin.cons_self_tail B
      simp_rw [key]
      refine Eq.trans (card_filter_prod (α := Fin (k + 1))
        (β := (sampC w C base k (j + 1) (by omega)).Tape) (fun t =>
        decide (t.1.val < r) = B 0 ∧
          samp w C base k (j + 1) (by omega) t.2 (if t.1.val < r then r - 1 else r) =
            Fin.tail B)) ?_
      have hBt := cnt_tail B
      by_cases hb : B 0 = true
      · rw [if_pos hb] at hBt
        have hr : r ≤ k + 1 := by have := cnt_le B; omega
        have : ∀ ρ : Fin (k + 1), (univ.filter fun t =>
            decide (ρ.val < r) = B 0 ∧
              samp w C base k (j + 1) (by omega) t (if ρ.val < r then r - 1 else r) =
                Fin.tail B).card =
            if ρ.val < r then (r - 1).factorial * (k - (r - 1)).factorial else 0 := by
          intro ρ
          by_cases hρ : ρ.val < r
          · simp only [hρ, decide_true, hb, true_and, if_true]
            exact card_samp w C base k (j + 1) _ (r - 1) (Fin.tail B) (by omega)
          · simp [hρ, hb]
        rw [sum_congr rfl fun ρ _ => this ρ, sum_ite, sum_const_zero, add_zero, sum_const,
          card_fin_lt _ _ hr, smul_eq_mul]
        obtain ⟨r', rfl⟩ : ∃ r', r = r' + 1 := ⟨r - 1, by omega⟩
        simp only [Nat.add_sub_cancel]
        rw [Nat.factorial_succ, show k + 1 - (r' + 1) = k - r' by omega]
        ring
      · have hb' : B 0 = false := by simpa using hb
        rw [if_neg hb] at hBt
        have hr : r ≤ k := by have := cnt_le (Fin.tail B); omega
        have : ∀ ρ : Fin (k + 1), (univ.filter fun t =>
            decide (ρ.val < r) = B 0 ∧
              samp w C base k (j + 1) (by omega) t (if ρ.val < r then r - 1 else r) =
                Fin.tail B).card =
            if ¬ ρ.val < r then r.factorial * (k - r).factorial else 0 := by
          intro ρ
          by_cases hρ : ρ.val < r
          · simp [hρ, hb']
          · simp only [hρ, decide_false, hb', true_and, if_false, not_false_eq_true, if_true]
            exact card_samp w C base k (j + 1) _ r (Fin.tail B) (by omega)
        rw [sum_congr rfl fun ρ _ => this ρ, sum_ite, sum_const_zero, add_zero, sum_const,
          card_fin_ge _ _ (by omega), smul_eq_mul]
        rw [show k + 1 - r = (k - r) + 1 by omega, Nat.factorial_succ]
        ring
end OptShuffleAux
end
section
namespace OptShuffleAux
open OblivCircuit Finset
theorem sampGate_apply_C (w C a k : ℕ) (h : C ≠ a) (mem : ℕ → Word w) (ρ : Fin (sampGate w C a k h).m) :
    (sampGate w C a k h).apply mem ρ C =
      wnat w ((mem C).val - if ρ.val < (mem C).val then 1 else 0) := by
  exact Gate.apply_addr (sampGate w C a k h) mem ρ ⟨0, by simp [sampGate]⟩
theorem sampGate_apply_a (w C a k : ℕ) (h : C ≠ a) (mem : ℕ → Word w) (ρ : Fin (sampGate w C a k h).m) :
    (sampGate w C a k h).apply mem ρ a = bitw w (decide (ρ.val < (mem C).val)) := by
  exact Gate.apply_addr (sampGate w C a k h) mem ρ ⟨1, by simp [sampGate]⟩
theorem sampGate_apply_other (w C a k : ℕ) (h : C ≠ a) (mem : ℕ → Word w) (ρ : Fin (sampGate w C a k h).m)
    (b : ℕ) (hb1 : b ≠ C) (hb2 : b ≠ a) : (sampGate w C a k h).apply mem ρ b = mem b := by
  apply Gate.apply_of_not_mem
  intro i
  fin_cases i <;> simp [sampGate] <;> omega
theorem run_sampC_frame (w C base : ℕ) : ∀ (k j : ℕ) (h : base + j + k ≤ C)
    (t : (sampC w C base k j h).Tape) (mem : ℕ → Word w) (a : ℕ), a ≠ C →
    (a < base + j ∨ base + j + k ≤ a) → Circuit.run (sampC w C base k j h) t mem a = mem a
  | 0, _, _, _, _, _, _, _ => rfl
  | k + 1, j, h, t, mem, a, haC, ha => by
      obtain ⟨ρ, t⟩ := t
      show Circuit.run (sampC w C base k (j + 1) _) t
        ((sampGate w C (base + j) k (by omega)).apply mem ρ) a = _
      rw [run_sampC_frame w C base k (j + 1) _ t _ a haC (by omega)]
      exact sampGate_apply_other w C (base + j) k _ mem ρ a haC (by omega)
theorem run_sampC_bits (w C base : ℕ) : ∀ (k j : ℕ) (h : base + j + k ≤ C)
    (t : (sampC w C base k j h).Tape) (mem : ℕ → Word w) (r : ℕ), r < 2 ^ w →
    mem C = wnat w r → ∀ i : Fin k,
      Circuit.run (sampC w C base k j h) t mem (base + j + i) = bitw w (samp w C base k j h t r i)
  | 0, _, _, _, _, _, _, _, i => i.elim0
  | k + 1, j, h, t, mem, r, hr, hC, i => by
      obtain ⟨ρ, t⟩ := t
      show Circuit.run (sampC w C base k (j + 1) _) t
        ((sampGate w C (base + j) k (by omega)).apply mem ρ) (base + j + i) =
          bitw w ((Fin.cons (decide (ρ.val < r))
            (samp w C base k (j + 1) (by omega) t (if ρ.val < r then r - 1 else r)) :
              Fin (k + 1) → Bool) i)
      have hCv : (mem C).val = r := by rw [hC]; exact wnat_val hr
      refine Fin.cases ?_ (fun i' => ?_) i
      · rw [run_sampC_frame w C base k (j + 1) _ t _ _ (by simp; omega) (by simp)]
        simp only [Fin.val_zero, add_zero, Fin.cons_zero]
        rw [sampGate_apply_a, hCv]
      · have hm : (sampGate w C (base + j) k (by omega)).apply mem ρ C =
            wnat w (if ρ.val < r then r - 1 else r) := by
          rw [sampGate_apply_C, hCv]
          split_ifs <;> rfl
        have := run_sampC_bits w C base k (j + 1) (by omega) t _
          (if ρ.val < r then r - 1 else r) (by split_ifs <;> omega) hm i'
        simp only [Fin.val_succ, Fin.cons_succ]
        rw [show base + j + (i'.val + 1) = base + (j + 1) + i'.val by omega, this]
def cntGate (w s C i : ℕ) (mark : Word w → Bool) (h : s * i ≠ C) : Gate (Word w) where
  k := 2
  addr := ![s * i, C]
  addr_inj := two_inj h
  m := 1
  m_pos := Nat.one_pos
  f := fun v _ => ![v 0, wnat w ((v 1).val + if mark (v 0) then 1 else 0)]
theorem cntGate_apply_C (w s C i : ℕ) (mark : Word w → Bool) (h : s * i ≠ C)
    (mem : ℕ → Word w) (ρ : Fin (cntGate w s C i mark h).m) :
    (cntGate w s C i mark h).apply mem ρ C =
      wnat w ((mem C).val + if mark (mem (s * i)) then 1 else 0) :=
  Gate.apply_addr (cntGate w s C i mark h) mem ρ (⟨1, Nat.one_lt_two⟩ : Fin 2)
theorem lt_of_mul {s j k C : ℕ} (hs : 0 < s) (h : s * (j + (k + 1)) ≤ C) : s * j < C := by
  have : s * j < s * (j + (k + 1)) := Nat.mul_lt_mul_of_pos_left (by omega) hs
  omega
theorem mul_mono' {s j k C : ℕ} (h : s * (j + (k + 1)) ≤ C) : s * (j + 1 + k) ≤ C := by
  rwa [show j + 1 + k = j + (k + 1) by omega]
def cntC (w s C : ℕ) (mark : Word w → Bool) (hs : 0 < s) :
    (k j : ℕ) → s * (j + k) ≤ C → Circuit (Word w)
  | 0, _, _ => []
  | k + 1, j, h => cntGate w s C j mark (lt_of_mul hs h).ne ::
      cntC w s C mark hs k (j + 1) (mul_mono' h)
theorem cntC_cost (w s C : ℕ) (mark : Word w → Bool) (hs : 0 < s) :
    ∀ k j h, (cntC w s C mark hs k j h).cost = 2 * k
  | 0, _, _ => rfl
  | k + 1, j, h => by
      rw [cntC, cost_cons, cntC_cost w s C mark hs k (j + 1)]
      simp only [cntGate]; ring
theorem cntC_arity (w s C : ℕ) (mark : Word w → Bool) (hs : 0 < s) :
    ∀ k j h, (cntC w s C mark hs k j h).MaxArity 2
  | 0, _, _ => fun g hg => by simp [cntC] at hg
  | k + 1, j, h => maxArity_cons (by simp [cntGate]) (cntC_arity w s C mark hs k (j + 1) _)
theorem cntC_det (w s C : ℕ) (mark : Word w → Bool) (hs : 0 < s) :
    ∀ k j h, (cntC w s C mark hs k j h).Deterministic
  | 0, _, _ => fun g hg => by simp [cntC] at hg
  | k + 1, j, h => by
      intro g hg
      rcases List.mem_cons.1 hg with rfl | hg
      · rfl
      · exact cntC_det w s C mark hs k (j + 1) _ g hg
theorem run_cntC (w s C : ℕ) (mark : Word w → Bool) (hs : 0 < s) :
    ∀ (k j : ℕ) (h : s * (j + k) ≤ C) (t : (cntC w s C mark hs k j h).Tape)
    (mem : ℕ → Word w), (mem C).val + k < 2 ^ w → ∀ a,
      Circuit.run (cntC w s C mark hs k j h) t mem a =
        if a = C then
          wnat w ((mem C).val + ∑ i : Fin k, if mark (mem (s * (j + i))) then 1 else 0)
        else mem a
  | 0, j, h, t, mem, hk, a => by
      show mem a = _
      split_ifs with ha
      · subst ha; simp only [univ_eq_empty, sum_empty, add_zero]
        exact (Fin.ext (wnat_val (by omega))).symm
      · rfl
  | k + 1, j, h, t, mem, hk, a => by
      obtain ⟨ρ, t⟩ := t
      show Circuit.run (cntC w s C mark hs k (j + 1) _) t
        ((cntGate w s C j mark (lt_of_mul hs h).ne).apply mem ρ) a = _
      have hjC : s * j < C := lt_of_mul hs h
      have hother : ∀ b, b ≠ C →
          (cntGate w s C j mark (lt_of_mul hs h).ne).apply mem ρ b = mem b := by
        intro b hb
        by_cases hbj : b = s * j
        · subst hbj
          exact Gate.apply_addr (cntGate w s C j mark (lt_of_mul hs h).ne) mem ρ
            (⟨0, Nat.two_pos⟩ : Fin 2)
        · apply Gate.apply_of_not_mem
          intro i; fin_cases i <;> simp [cntGate] <;> omega
      have hgC : (cntGate w s C j mark (lt_of_mul hs h).ne).apply mem ρ C =
          wnat w ((mem C).val + if mark (mem (s * j)) then 1 else 0) :=
        cntGate_apply_C w s C j mark _ mem ρ
      have hgCv : ((cntGate w s C j mark (lt_of_mul hs h).ne).apply mem ρ C).val =
          (mem C).val + if mark (mem (s * j)) then 1 else 0 := by
        rw [hgC]; apply wnat_val; split_ifs <;> omega
      rw [run_cntC w s C mark hs k (j + 1) _ t _ (by rw [hgCv]; split_ifs <;> omega) a]
      split_ifs with ha
      · rw [hgCv, Fin.sum_univ_succ]
        simp only [Fin.val_zero, add_zero, Fin.val_succ]
        have : ∀ i : Fin k, (cntGate w s C j mark (lt_of_mul hs h).ne).apply mem ρ
            (s * (j + 1 + i)) = mem (s * (j + (i + 1))) := by
          intro i
          rw [hother _ ?_, show j + 1 + i.val = j + (i.val + 1) by omega]
          have : s * (j + 1 + i) < s * (j + (k + 1)) :=
            Nat.mul_lt_mul_of_pos_left (by omega) hs
          omega
        simp only [this]
        congr 1
        ring
      · exact hother a ha
end OptShuffleAux
end
section
namespace OptShuffleAux
open OblivCircuit Finset
theorem uprob_equiv {Ω Ω' : Type*} [Fintype Ω] [Fintype Ω'] (e : Ω ≃ Ω') (E : Ω' → Prop) :
    uprob (fun ω => E (e ω)) = uprob E := by
  classical
  rw [uprob_eq, uprob_eq, Fintype.card_congr e]
  congr 2
  refine Finset.card_bij (fun ω _ => e ω) ?_ ?_ ?_
  · intro a ha; simpa using ha
  · intro a _ b _ h; exact e.injective h
  · intro b hb; exact ⟨e.symm b, by simpa using hb, by simp⟩
theorem uprob_prod_irrel {Ω Q : Type*} [Fintype Ω] [Fintype Q] [Nonempty Q] (E : Ω → Prop) :
    uprob (fun q : Ω × Q => E q.1) = uprob E := by
  classical
  rw [uprob_eq, uprob_eq]
  have : (univ.filter fun q : Ω × Q => E q.1) = (univ.filter E) ×ˢ (univ : Finset Q) := by
    ext q; simp
  rw [this, card_product, Fintype.card_prod, card_univ]
  have hQ : (0 : ℝ) < Fintype.card Q := by exact_mod_cast Fintype.card_pos
  push_cast
  rw [mul_div_mul_right _ _ hQ.ne']
instance tape_nonempty {W : Type} : (c : Circuit W) → Nonempty (Circuit.Tape c)
  | [] => ⟨PUnit.unit⟩
  | g :: c => by
      haveI := tape_nonempty c
      haveI : Nonempty (Fin g.m) := ⟨⟨0, g.m_pos⟩⟩
      exact inferInstanceAs (Nonempty (Fin g.m × Circuit.Tape c))
theorem card_filter_equiv_fst {T X Y : Type*} [Fintype T] [Fintype X] [Fintype Y]
    (e : T ≃ X × Y) (P : X → Prop) [DecidablePred P] :
    (univ.filter fun t => P (e t).1).card = (univ.filter P).card * Fintype.card Y := by
  rw [← card_univ (α := Y), ← card_product]
  refine Finset.card_bij (fun t _ => e t) ?_ ?_ ?_
  · intro a ha; simpa using ha
  · intro a _ b _ h; exact e.injective h
  · intro b hb; exact ⟨e.symm b, by simpa using hb, by simp⟩
theorem card_filter_equiv_snd {T X Y : Type*} [Fintype T] [Fintype X] [Fintype Y]
    (e : T ≃ X × Y) (P : Y → Prop) [DecidablePred P] :
    (univ.filter fun t => P (e t).2).card = Fintype.card X * (univ.filter P).card := by
  rw [← card_univ (α := X), ← card_product]
  refine Finset.card_bij (fun t _ => e t) ?_ ?_ ?_
  · intro a ha; simpa using ha
  · intro a _ b _ h; exact e.injective h
  · intro b hb; exact ⟨e.symm b, by simpa using hb, by simp⟩
def zeroGate (w C : ℕ) : Gate (Word w) where
  k := 1
  addr := ![C]
  addr_inj := fun i j _ => Subsingleton.elim i j
  m := 1
  m_pos := Nat.one_pos
  f := fun _ _ => ![Word.zero w]
theorem zeroGate_apply (w C : ℕ) (mem : ℕ → Word w) (ρ : Fin (zeroGate w C).m) (a : ℕ) :
    (zeroGate w C).apply mem ρ a = if a = C then Word.zero w else mem a := by
  split_ifs with h
  · rw [h]; exact Gate.apply_addr (zeroGate w C) mem ρ (⟨0, Nat.one_pos⟩ : Fin 1)
  · apply Gate.apply_of_not_mem
    intro i; fin_cases i; simp [zeroGate]; exact Ne.symm h
section Stab
variable {n : ℕ} (m : Fin n → Bool)
abbrev FixF := {π : Equiv.Perm (Fin n) // ∀ i, m i = false → π i = i}
abbrev FixH := {π : Equiv.Perm (Fin n) // ∀ i, m i = true → π i = i}
theorem fixF_pres (π : FixF m) : m ∘ π.1 = m := by
  funext i
  simp only [Function.comp]
  by_cases hi : m i = false
  · rw [π.2 i hi]
  · have hπi : m (π.1 i) = true := by
      by_contra h
      have h' : m (π.1 i) = false := by simpa using h
      have e := π.1.injective (π.2 _ h')
      rw [e] at h'; exact hi h'
    rw [hπi]; simpa using hi
theorem fixH_pres (π : FixH m) : m ∘ π.1 = m := by
  funext i
  simp only [Function.comp]
  by_cases hi : m i = true
  · rw [π.2 i hi]
  · have hπi : m (π.1 i) = false := by
      by_contra h
      have h' : m (π.1 i) = true := by simpa using h
      have e := π.1.injective (π.2 _ h')
      rw [e] at h'; exact hi h'
    rw [hπi]; simpa using hi
def stabMul (p : FixF m × FixH m) : Equiv.Perm (Fin n) := p.1.1 * p.2.1
theorem stabMul_pres (p : FixF m × FixH m) : m ∘ stabMul m p = m := by
  unfold stabMul
  rw [Equiv.Perm.coe_mul, ← Function.comp_assoc, fixF_pres, fixH_pres]
theorem stabMul_inj : Function.Injective (stabMul m) := by
  rintro ⟨π, δ⟩ ⟨π', δ'⟩ h
  simp only [stabMul] at h
  have hd : ∀ i, m i = false → δ.1 i = δ'.1 i := by
    intro i hi
    have e := congrArg (fun f : Equiv.Perm (Fin n) => f i) h
    simp only [Equiv.Perm.mul_apply] at e
    have h1 : m (δ.1 i) = false := by rw [← hi]; exact congrFun (fixH_pres m δ) i
    have h2 : m (δ'.1 i) = false := by rw [← hi]; exact congrFun (fixH_pres m δ') i
    rwa [π.2 _ h1, π'.2 _ h2] at e
  have hdd : δ = δ' := by
    apply Subtype.ext; ext i
    cases hi : m i
    · rw [hd i hi]
    · rw [δ.2 i hi, δ'.2 i hi]
  subst hdd
  have : π.1 = π'.1 := mul_right_cancel h
  rw [Subtype.ext this]
theorem stabMul_surj (ρ : Equiv.Perm (Fin n)) (hρ : m ∘ ρ = m) : ∃ p, stabMul m p = ρ := by
  have hρ' : ∀ i, m (ρ i) = m i := fun i => congrFun hρ i
  have h1 : ∀ x, (m (ρ x) = true) ↔ (m x = true) := fun x => by rw [hρ']
  have h2 : ∀ x, (m (ρ x) = false) ↔ (m x = false) := fun x => by rw [hρ']
  let π : Equiv.Perm (Fin n) := Equiv.Perm.ofSubtype (ρ.subtypePerm (p := fun x => m x = true) h1)
  let δ : Equiv.Perm (Fin n) := Equiv.Perm.ofSubtype (ρ.subtypePerm (p := fun x => m x = false) h2)
  have hπ : ∀ i, m i = false → π i = i := fun i hi =>
    Equiv.Perm.ofSubtype_subtypePerm_of_not_mem h1 (by simp [hi])
  have hδ : ∀ i, m i = true → δ i = i := fun i hi =>
    Equiv.Perm.ofSubtype_subtypePerm_of_not_mem h2 (by simp [hi])
  refine ⟨(⟨π, hπ⟩, ⟨δ, hδ⟩), ?_⟩
  ext i
  simp only [stabMul, Equiv.Perm.mul_apply]
  cases hi : m i
  · have hdi : δ i = ρ i := Equiv.Perm.ofSubtype_subtypePerm_of_mem h2 hi
    rw [hdi, hπ _ (by rw [hρ']; exact hi)]
  · rw [hδ i hi]
    exact congrArg _ (Equiv.Perm.ofSubtype_subtypePerm_of_mem h1 hi)
end Stab
end OptShuffleAux
end
section
namespace OptShuffleAux
open OblivCircuit Finset
variable {W : Type}
abbrev CP := {p : ℕ × ℕ // p.1 ≠ p.2}
def copyGate (a b : ℕ) (h : a ≠ b) : Gate W where
  k := 2
  addr := ![a, b]
  addr_inj := two_inj h
  m := 1
  m_pos := Nat.one_pos
  f := fun v _ => ![v 0, v 0]
theorem copyGate_apply (a b : ℕ) (h : a ≠ b) (mem : ℕ → W) (ρ : Fin (copyGate a b h : Gate W).m)
    (c : ℕ) : (copyGate a b h : Gate W).apply mem ρ c = if c = b then mem a else mem c := by
  split_ifs with hc
  · rw [hc]; exact Gate.apply_addr (copyGate a b h) mem ρ (⟨1, Nat.one_lt_two⟩ : Fin 2)
  · by_cases hca : c = a
    · rw [hca]; exact Gate.apply_addr (copyGate a b h) mem ρ (⟨0, Nat.two_pos⟩ : Fin 2)
    · apply Gate.apply_of_not_mem
      intro i; fin_cases i <;> simp [copyGate] <;> omega
def copyC (ps : List CP) : Circuit W := ps.map fun p => copyGate p.1.1 p.1.2 p.2
theorem copyC_cost (ps : List CP) : (copyC ps : Circuit W).cost = 2 * ps.length := by
  induction ps with
  | nil => simp [copyC, cost_nil]
  | cons p ps ih =>
      simp only [copyC, List.map_cons] at ih ⊢
      rw [cost_cons, ih]
      simp [copyGate]; ring
theorem copyC_arity (ps : List CP) : (copyC ps : Circuit W).MaxArity 2 := by
  intro g hg
  simp only [copyC, List.mem_map] at hg
  obtain ⟨p, _, rfl⟩ := hg
  simp [copyGate]
theorem copyC_det (ps : List CP) : (copyC ps : Circuit W).Deterministic := by
  intro g hg
  simp only [copyC, List.mem_map] at hg
  obtain ⟨p, _, rfl⟩ := hg
  rfl
def Safe (ps : List CP) : Prop := ps.Pairwise fun p q => p.1.2 ≠ q.1.2 ∧ p.1.2 ≠ q.1.1
theorem run_copyC_other : ∀ (ps : List CP) (t : (copyC ps : Circuit W).Tape) (mem : ℕ → W)
    (a : ℕ), (∀ p ∈ ps, p.1.2 ≠ a) → Circuit.run (copyC ps) t mem a = mem a
  | [], _, _, _, _ => rfl
  | p :: ps, t, mem, a, ha => by
      obtain ⟨ρ, t⟩ := t
      show Circuit.run (copyC ps) t ((copyGate p.1.1 p.1.2 p.2 : Gate W).apply mem ρ) a = _
      rw [run_copyC_other ps t _ a (fun q hq => ha q (List.mem_cons_of_mem _ hq)), copyGate_apply,
        if_neg (Ne.symm (ha p List.mem_cons_self))]
theorem run_copyC_dst : ∀ (ps : List CP), Safe ps → ∀ (t : (copyC ps : Circuit W).Tape)
    (mem : ℕ → W), ∀ p ∈ ps, Circuit.run (copyC ps) t mem p.1.2 = mem p.1.1
  | [], _, _, _, p, hp => by simp at hp
  | q :: ps, hsafe, t, mem, p, hp => by
      obtain ⟨ρ, t⟩ := t
      show Circuit.run (copyC ps) t ((copyGate q.1.1 q.1.2 q.2 : Gate W).apply mem ρ) p.1.2 = _
      rw [Safe, List.pairwise_cons] at hsafe
      rcases List.mem_cons.1 hp with rfl | hp
      · rw [run_copyC_other ps t _ _ (fun r hr => Ne.symm (hsafe.1 r hr).1), copyGate_apply, if_pos rfl]
      · rw [run_copyC_dst ps hsafe.2 t _ p hp, copyGate_apply,
          if_neg (Ne.symm (hsafe.1 p hp).2)]
def setGate (a : ℕ) (v : W) : Gate W where
  k := 1
  addr := ![a]
  addr_inj := fun i j _ => Subsingleton.elim i j
  m := 1
  m_pos := Nat.one_pos
  f := fun _ _ => ![v]
theorem setGate_apply (a : ℕ) (v : W) (mem : ℕ → W) (ρ : Fin (setGate a v).m) (c : ℕ) :
    (setGate a v).apply mem ρ c = if c = a then v else mem c := by
  split_ifs with h
  · rw [h]; exact Gate.apply_addr (setGate a v) mem ρ (⟨0, Nat.one_pos⟩ : Fin 1)
  · apply Gate.apply_of_not_mem
    intro i; fin_cases i; simp [setGate]; exact Ne.symm h
def setC (ps : List (ℕ × W)) : Circuit W := ps.map fun p => setGate p.1 p.2
theorem setC_cost (ps : List (ℕ × W)) : (setC ps).cost = ps.length := by
  induction ps with
  | nil => rfl
  | cons p ps ih =>
      simp only [setC, List.map_cons] at ih ⊢
      rw [cost_cons, ih]; simp [setGate]; ring
theorem setC_arity (ps : List (ℕ × W)) : (setC ps).MaxArity 1 := by
  intro g hg
  simp only [setC, List.mem_map] at hg
  obtain ⟨p, _, rfl⟩ := hg
  simp [setGate]
theorem setC_det (ps : List (ℕ × W)) : (setC ps).Deterministic := by
  intro g hg
  simp only [setC, List.mem_map] at hg
  obtain ⟨p, _, rfl⟩ := hg
  rfl
theorem run_setC_other : ∀ (ps : List (ℕ × W)) (t : (setC ps).Tape) (mem : ℕ → W)
    (a : ℕ), (∀ p ∈ ps, p.1 ≠ a) → Circuit.run (setC ps) t mem a = mem a
  | [], _, _, _, _ => rfl
  | p :: ps, t, mem, a, ha => by
      obtain ⟨ρ, t⟩ := t
      show Circuit.run (setC ps) t ((setGate p.1 p.2).apply mem ρ) a = _
      rw [run_setC_other ps t _ a (fun q hq => ha q (List.mem_cons_of_mem _ hq)), setGate_apply,
        if_neg (Ne.symm (ha p List.mem_cons_self))]
theorem run_setC_mem : ∀ (ps : List (ℕ × W)), ps.Pairwise (fun p q => p.1 ≠ q.1) →
    ∀ (t : (setC ps).Tape) (mem : ℕ → W), ∀ p ∈ ps, Circuit.run (setC ps) t mem p.1 = p.2
  | [], _, _, _, p, hp => by simp at hp
  | q :: ps, hd, t, mem, p, hp => by
      obtain ⟨ρ, t⟩ := t
      show Circuit.run (setC ps) t ((setGate q.1 q.2).apply mem ρ) p.1 = _
      rw [List.pairwise_cons] at hd
      rcases List.mem_cons.1 hp with rfl | hp
      · rw [run_setC_other ps t _ _ (fun r hr => Ne.symm (hd.1 r hr)), setGate_apply, if_pos rfl]
      · exact run_setC_mem ps hd.2 t _ p hp
end OptShuffleAux
end
section
namespace OptShuffleAux
open OblivCircuit Finset
def firstBlock (n₀ n₁ : ℕ) : Fin (n₀ + n₁) → Bool := fun i => decide ((i : ℕ) < n₀)
theorem blockPerm_castAdd {n₀ n₁ : ℕ} (π₀ : Equiv.Perm (Fin n₀)) (π₁ : Equiv.Perm (Fin n₁))
    (i : Fin n₀) : OptShuffle.blockPerm π₀ π₁ (Fin.castAdd n₁ i) = Fin.castAdd n₁ (π₀ i) := by
  simp [OptShuffle.blockPerm]
theorem blockPerm_natAdd {n₀ n₁ : ℕ} (π₀ : Equiv.Perm (Fin n₀)) (π₁ : Equiv.Perm (Fin n₁))
    (j : Fin n₁) : OptShuffle.blockPerm π₀ π₁ (Fin.natAdd n₀ j) = Fin.natAdd n₀ (π₁ j) := by
  simp [OptShuffle.blockPerm]
def bP {n₀ n₁ : ℕ} (p : Equiv.Perm (Fin n₀) × Equiv.Perm (Fin n₁)) : Equiv.Perm (Fin (n₀ + n₁)) :=
  OptShuffle.blockPerm p.1 p.2
theorem bP_pres {n₀ n₁ : ℕ} (p : Equiv.Perm (Fin n₀) × Equiv.Perm (Fin n₁)) :
    firstBlock n₀ n₁ ∘ bP p = firstBlock n₀ n₁ := by
  funext k
  refine Fin.addCases (fun i => ?_) (fun j => ?_) k
  · simp only [Function.comp, bP, blockPerm_castAdd, firstBlock, Fin.coe_castAdd]
    simp
  · simp only [Function.comp, bP, blockPerm_natAdd, firstBlock, Fin.coe_natAdd]
    simp
theorem bP_inj {n₀ n₁ : ℕ} : Function.Injective (bP (n₀ := n₀) (n₁ := n₁)) := by
  rintro ⟨π₀, π₁⟩ ⟨π₀', π₁'⟩ h
  simp only [bP] at h
  have h0 : π₀ = π₀' := by
    ext i
    have := congrArg (fun f : Equiv.Perm (Fin (n₀ + n₁)) => (f (Fin.castAdd n₁ i) : ℕ)) h
    simpa [blockPerm_castAdd] using this
  have h1 : π₁ = π₁' := by
    ext j
    have := congrArg (fun f : Equiv.Perm (Fin (n₀ + n₁)) => (f (Fin.natAdd n₀ j) : ℕ)) h
    simpa [blockPerm_natAdd] using this
  rw [h0, h1]
theorem bP_surj {n₀ n₁ : ℕ} (ρ : Equiv.Perm (Fin (n₀ + n₁)))
    (hρ : firstBlock n₀ n₁ ∘ ρ = firstBlock n₀ n₁) : ∃ p, bP p = ρ := by
  have hm : ∀ k, ((ρ k : ℕ) < n₀ ↔ (k : ℕ) < n₀) := by
    intro k
    have := congrFun hρ k
    simp only [Function.comp, firstBlock] at this
    simpa using this
  let f₀ : Fin n₀ → Fin n₀ := fun i => ⟨ρ (Fin.castAdd n₁ i), (hm _).2 (by simp)⟩
  let f₁ : Fin n₁ → Fin n₁ := fun j => ⟨ρ (Fin.natAdd n₀ j) - n₀, by
    have h1 : ¬ ((ρ (Fin.natAdd n₀ j) : ℕ) < n₀) := fun h => by
      have := (hm _).1 h; simp at this
    have := (ρ (Fin.natAdd n₀ j)).2
    omega⟩
  have hf₀ : Function.Injective f₀ := by
    intro a b h
    have : ρ (Fin.castAdd n₁ a) = ρ (Fin.castAdd n₁ b) := Fin.ext (by simpa [f₀] using h)
    have := ρ.injective this
    exact Fin.castAdd_injective _ _ this
  have hf₁ : Function.Injective f₁ := by
    intro a b h
    have ha : ¬ ((ρ (Fin.natAdd n₀ a) : ℕ) < n₀) := fun h => by
      have := (hm _).1 h; simp at this
    have hb : ¬ ((ρ (Fin.natAdd n₀ b) : ℕ) < n₀) := fun h => by
      have := (hm _).1 h; simp at this
    have h' : (ρ (Fin.natAdd n₀ a) : ℕ) = ρ (Fin.natAdd n₀ b) := by
      simp only [f₁, Fin.mk.injEq] at h; omega
    have := ρ.injective (Fin.ext h')
    exact Fin.natAdd_injective _ _ this
  let π₀ := Equiv.ofBijective f₀ (Finite.injective_iff_bijective.1 hf₀)
  let π₁ := Equiv.ofBijective f₁ (Finite.injective_iff_bijective.1 hf₁)
  refine ⟨(π₀, π₁), ?_⟩
  ext k
  refine Fin.addCases (fun i => ?_) (fun j => ?_) k
  · simp only [bP, blockPerm_castAdd, Fin.coe_castAdd]
    rfl
  · simp only [bP, blockPerm_natAdd, Fin.coe_natAdd]
    have h1 : ¬ ((ρ (Fin.natAdd n₀ j) : ℕ) < n₀) := fun h => by
      have := (hm _).1 h; simp at this
    show n₀ + ((ρ (Fin.natAdd n₀ j) : ℕ) - n₀) = _
    omega
end OptShuffleAux
end
section
namespace OptShuffleAux
open OblivCircuit OptCompact Finset
def DistStmt : Prop :=
  ∀ (w s n : ℕ) (hs : 0 < s) (mark : Word w → Bool) (hn : n < 2 ^ w),
    ∃ c : Circuit (Word w), c.Deterministic ∧ c.MaxArity 8 ∧ c.cost ≤ 2 ^ 1000 * s * n ∧
      ∃ σ : (Fin n → Bool) → (Fin n → Bool) → Equiv.Perm (Fin n),
      ∀ (x : Fin n → Rec w s) (A : Fin n → Bool),
        countMarked (fun r => mark (header hs r)) x = (Finset.univ.filter fun i => A i = true).card →
        ∀ t : c.Tape,
          readRecs w s n 0 (c.run t (loadRecsBits x A))
              = x ∘ σ (fun i => mark (header hs (x i))) A ∧
          IsDistribution (fun r => mark (header hs r)) x A
            (readRecs w s n 0 (c.run t (loadRecsBits x A)))
theorem loadRecs_header {w s n : ℕ} (hs : 0 < s) (x : Fin n → Rec w s) (i : Fin n) :
    loadRecs x (s * i) = header hs (x i) := by
  have h : s * i < s * n := Nat.mul_lt_mul_of_pos_left i.2 hs
  unfold loadRecs header
  rw [dif_pos h]
  have e1 : (⟨s * i / s, by rw [Nat.mul_div_cancel_left _ hs]; exact i.2⟩ : Fin n)
      = i := Fin.ext (by simp [Nat.mul_div_cancel_left _ hs])
  have e2 : (⟨s * i % s, Nat.mod_lt _ hs⟩ : Fin s) = ⟨0, hs⟩ := Fin.ext (by simp)
  dsimp only
  rw [e1, e2]
theorem loadRecs_high {w s n : ℕ} (x : Fin n → Rec w s) (a : ℕ) (ha : s * n ≤ a) :
    loadRecs x a = Word.zero w := by
  unfold loadRecs; rw [dif_neg (by omega)]
theorem maxArity_mono {W : Type} {c : Circuit W} {K L : ℕ} (h : c.MaxArity K) (hKL : K ≤ L) :
    c.MaxArity L := fun g hg => (h g hg).trans hKL
theorem maxSample_mono {W : Type} {c : Circuit W} {K L : ℕ} (h : c.MaxSample K) (hKL : K ≤ L) :
    c.MaxSample L := fun g hg => (h g hg).trans hKL
section RD
variable (w s n : ℕ) (mark : Word w → Bool) (hs : 0 < s)
abbrev rdC1 : Circuit (Word w) := cntC w s (s * n + n) mark hs n 0 (by simp)
abbrev rdC2 : Circuit (Word w) := sampC w (s * n + n) (s * n) n 0 (by omega)
abbrev rdC3 : Circuit (Word w) := [zeroGate w (s * n + n)]
abbrev rdPre : Circuit (Word w) := rdC1 w s n mark hs ++ (rdC2 w s n ++ rdC3 w s n)
def rdProj (t : (rdPre w s n mark hs).Tape) : (rdC2 w s n).Tape :=
  (tapeAppend (rdC2 w s n) (rdC3 w s n)
    (tapeAppend (rdC1 w s n mark hs) (rdC2 w s n ++ rdC3 w s n) t).2).1
def rdA (t : (rdPre w s n mark hs).Tape) (r : ℕ) : Fin n → Bool :=
  samp w (s * n + n) (s * n) n 0 (by omega) (rdProj w s n mark hs t) r
theorem run_rdPre (hn : n < 2 ^ w) (x : Fin n → Rec w s) (t : (rdPre w s n mark hs).Tape) :
    Circuit.run (rdPre w s n mark hs) t (loadRecs x) =
      loadRecsBits x (rdA w s n mark hs t (cnt fun i => mark (header hs (x i)))) := by
  set r := cnt fun i => mark (header hs (x i)) with hr
  have hrn : r ≤ n := cnt_le _
  unfold rdPre
  rw [run_append, run_append]
  set t1 := (tapeAppend (rdC1 w s n mark hs) (rdC2 w s n ++ rdC3 w s n) t).1
  set t23 := (tapeAppend (rdC1 w s n mark hs) (rdC2 w s n ++ rdC3 w s n) t).2
  set t2 := (tapeAppend (rdC2 w s n) (rdC3 w s n) t23).1
  set t3 := (tapeAppend (rdC2 w s n) (rdC3 w s n) t23).2
  have hC0 : (loadRecs x (s * n + n)).val = 0 := by
    rw [loadRecs_high x _ (by omega)]; rfl
  have h1 : ∀ a, Circuit.run (rdC1 w s n mark hs) t1 (loadRecs x) a =
      if a = s * n + n then wnat w r else loadRecs x a := by
    intro a
    unfold rdC1
    rw [run_cntC w s _ mark hs n 0 _ t1 _ (by rw [hC0]; omega) a]
    split_ifs
    · congr 1
      rw [hC0, zero_add, hr, cnt_eq_sum]
      refine sum_congr rfl fun i _ => ?_
      rw [zero_add, loadRecs_header hs x i]
    · rfl
  set mem1 := Circuit.run (rdC1 w s n mark hs) t1 (loadRecs x)
  have hmem1C : mem1 (s * n + n) = wnat w r := by rw [h1]; simp
  funext a
  show (zeroGate w (s * n + n)).apply (Circuit.run (rdC2 w s n) t2 mem1) t3.1 a = _
  rw [zeroGate_apply]
  unfold loadRecsBits
  by_cases haC : a = s * n + n
  · rw [if_pos haC, dif_neg (by omega), loadRecs_high x _ (by omega)]
  rw [if_neg haC]
  by_cases hab : s * n ≤ a ∧ a < s * n + n
  · rw [dif_pos hab]
    obtain ⟨i, rfl⟩ : ∃ i, a = s * n + 0 + i := ⟨a - s * n, by omega⟩
    have := run_sampC_bits w (s * n + n) (s * n) n 0 (by omega) t2 mem1 r (by omega) hmem1C
      ⟨i, by omega⟩
    simp only at this
    rw [this]
    unfold bitw rdA rdProj
    simp only [add_zero, Nat.add_sub_cancel_left]
    rfl
  · rw [dif_neg hab]
    rw [show Circuit.run (rdC2 w s n) t2 mem1 a = mem1 a from
      run_sampC_frame w (s * n + n) (s * n) n 0 (by omega) t2 mem1 a haC (by omega)]
    rw [h1, if_neg haC]
end RD
end OptShuffleAux
end
section
namespace OptShuffleAux
open OblivCircuit Finset
theorem divmod {d q r : ℕ} (hr : r < d) : (d * q + r) / d = q ∧ (d * q + r) % d = r := by
  have hd : 0 < d := by omega
  exact (Nat.div_mod_unique hd).2 ⟨by ring, hr⟩
theorem loadRecs_apply {w s n : ℕ} (x : Fin n → Rec w s) (i : Fin n) (j : Fin s) :
    loadRecs x (s * i + j) = x i j := by
  have hs : 0 < s := by have := j.2; omega
  have h : s * i + j < s * n := by
    have : s * (i + 1) ≤ s * n := Nat.mul_le_mul_left s i.2
    have := j.2; rw [Nat.mul_add] at *; omega
  obtain ⟨h1, h2⟩ := divmod (q := (i : ℕ)) j.2
  unfold loadRecs
  rw [dif_pos h]
  dsimp only
  congr 1
  · exact Fin.ext h1
  · exact Fin.ext h2
theorem mul_lt_of {s i n j : ℕ} (hi : i < n) (hj : j < s) : s * i + j < s * n := by
  have : s * (i + 1) ≤ s * n := Nat.mul_le_mul_left s hi
  rw [Nat.mul_add] at this; omega
def expandPairs (s n : ℕ) : List CP :=
  (List.range (s * n)).reverse.map fun a => ⟨(a, a + a / s + 1), by show a ≠ a + a / s + 1; generalize a / s = q; omega⟩
def compressPairs (s n : ℕ) : List CP :=
  (List.range (s * n)).map fun a => ⟨(a + a / s + 1, a), by show a + a / s + 1 ≠ a; generalize a / s = q; omega⟩
theorem expandPairs_safe (s n : ℕ) : Safe (expandPairs s n) := by
  unfold Safe expandPairs
  rw [List.pairwise_map, List.pairwise_reverse]
  refine (List.pairwise_lt_range).imp ?_
  intro a b hab
  have : a / s ≤ b / s := Nat.div_le_div_right hab.le
  show (b + b / s + 1 ≠ a + a / s + 1) ∧ (b + b / s + 1 ≠ a)
  generalize a / s = qa at *
  generalize b / s = qb at *
  constructor <;> omega
theorem compressPairs_safe (s n : ℕ) : Safe (compressPairs s n) := by
  unfold Safe compressPairs
  rw [List.pairwise_map]
  refine (List.pairwise_lt_range).imp ?_
  intro a b hab
  show (a ≠ b) ∧ (a ≠ b + b / s + 1)
  generalize b / s = qb
  constructor <;> omega
theorem expandPairs_length (s n : ℕ) : (expandPairs s n).length = s * n := by
  simp [expandPairs]
theorem compressPairs_length (s n : ℕ) : (compressPairs s n).length = s * n := by
  simp [compressPairs]
def tagPairs {w : ℕ} (s n : ℕ) (tag : ℕ → Word w) : List (ℕ × Word w) :=
  (List.range n).map fun i => ((s + 1) * i, tag i)
theorem tagPairs_nodup {w : ℕ} (s n : ℕ) (tag : ℕ → Word w) :
    (tagPairs s n tag).Pairwise fun p q => p.1 ≠ q.1 := by
  unfold tagPairs
  rw [List.pairwise_map]
  refine (List.pairwise_lt_range).imp ?_
  intro a b hab
  have : (s + 1) * a < (s + 1) * b := Nat.mul_lt_mul_of_pos_left hab (by omega)
  simp only; omega
def tagged {w s n : ℕ} (x : Fin n → Rec w s) (tag : ℕ → Word w) : Fin n → Rec w (s + 1) :=
  fun i => Fin.cons (tag i) (x i)
abbrev expandC (w s n : ℕ) (tag : ℕ → Word w) : Circuit (Word w) :=
  copyC (expandPairs s n) ++ setC (tagPairs s n tag)
theorem expandC_cost (w s n : ℕ) (tag : ℕ → Word w) :
    (expandC w s n tag).cost = 2 * (s * n) + n := by
  rw [expandC, cost_append, copyC_cost, setC_cost, expandPairs_length]
  simp [tagPairs]
theorem expandC_arity (w s n : ℕ) (tag : ℕ → Word w) : (expandC w s n tag).MaxArity 2 :=
  maxArity_append (copyC_arity _) (maxArity_mono (setC_arity _) (by norm_num))
theorem expandC_det (w s n : ℕ) (tag : ℕ → Word w) : (expandC w s n tag).Deterministic := by
  intro g hg
  rcases List.mem_append.1 hg with h | h
  exacts [copyC_det _ g h, setC_det _ g h]
theorem run_expandC {w s n : ℕ} (hs : 0 < s) (tag : ℕ → Word w) (x : Fin n → Rec w s)
    (t : (expandC w s n tag).Tape) :
    Circuit.run (expandC w s n tag) t (loadRecs x) = loadRecs (tagged x tag) := by
  unfold expandC
  rw [run_append]
  set t1 := (tapeAppend (copyC (expandPairs s n)) (setC (tagPairs s n tag)) t).1
  set t2 := (tapeAppend (copyC (expandPairs s n)) (setC (tagPairs s n tag)) t).2
  set M1 := Circuit.run (copyC (expandPairs s n) : Circuit (Word w)) t1 (loadRecs x)
  funext a
  by_cases hlt : a < (s + 1) * n
  · obtain ⟨i, j, hj, rfl⟩ : ∃ i j, j < s + 1 ∧ a = (s + 1) * i + j :=
      ⟨a / (s + 1), a % (s + 1), Nat.mod_lt _ (by omega), (Nat.div_add_mod a (s + 1)).symm⟩
    have hi : i < n := by
      by_contra h
      have : (s + 1) * n ≤ (s + 1) * i := Nat.mul_le_mul_left _ (by omega)
      omega
    rcases j with _ | j'
    ·
      have hmem : ((s + 1) * i, tag i) ∈ tagPairs s n tag := by
        simp only [tagPairs, List.mem_map, List.mem_range]; exact ⟨i, hi, rfl⟩
      have h1 := run_setC_mem _ (tagPairs_nodup s n tag) t2
        (Circuit.run (copyC (expandPairs s n) : Circuit (Word w)) t1 (loadRecs x)) _ hmem
      have h2 : loadRecs (tagged x tag) ((s + 1) * i) = tag i := by
        have := loadRecs_apply (tagged x tag) ⟨i, hi⟩ ⟨0, by omega⟩
        simpa [tagged] using this
      simp only [add_zero]
      rw [h2]
      exact h1
    ·
      have hj' : j' < s := by omega
      have hnot : ∀ p ∈ tagPairs s n tag, p.1 ≠ (s + 1) * i + (j' + 1) := by
        intro p hp
        simp only [tagPairs, List.mem_map, List.mem_range] at hp
        obtain ⟨i', _, rfl⟩ := hp
        have h1 := (divmod (d := s + 1) (q := i') (r := 0) (by omega)).2
        have h2 := (divmod (d := s + 1) (q := i) (r := j' + 1) (by omega)).2
        intro h
        simp only at h
        rw [add_zero, h] at h1
        omega
      rw [run_setC_other _ t2 _ _ hnot]
      have hb : s * i + j' < s * n := mul_lt_of hi hj'
      have hbs : (s * i + j') / s = i := (divmod (d := s) (q := i) (r := j') hj').1
      have hmem : (⟨(s * i + j', s * i + j' + (s * i + j') / s + 1),
          by show s * i + j' ≠ s * i + j' + (s * i + j') / s + 1; generalize (s * i + j') / s = q; omega⟩ : CP)
            ∈ expandPairs s n := by
        simp only [expandPairs, List.mem_map, List.mem_reverse, List.mem_range]
        exact ⟨s * i + j', hb, rfl⟩
      have h1 := run_copyC_dst _ (expandPairs_safe s n) t1 (loadRecs x) _ hmem
      simp only at h1
      rw [hbs] at h1
      rw [show (s + 1) * i + (j' + 1) = s * i + j' + i + 1 by ring]
      refine Eq.trans h1 ?_
      have h2 := loadRecs_apply x ⟨i, hi⟩ ⟨j', hj'⟩
      have h3 := loadRecs_apply (tagged x tag) ⟨i, hi⟩ ⟨j' + 1, hj⟩
      simp only at h2 h3
      rw [h2, show s * i + j' + i + 1 = (s + 1) * i + (j' + 1) by ring, h3]
      simp only [tagged]
      rw [show (⟨j' + 1, hj⟩ : Fin (s + 1)) = Fin.succ ⟨j', hj'⟩ from rfl, Fin.cons_succ]
  ·
    have hz : loadRecs (tagged x tag) a = Word.zero w := loadRecs_high _ _ (by omega)
    rw [hz]
    have hnot : ∀ p ∈ tagPairs s n tag, p.1 ≠ a := by
      intro p hp
      simp only [tagPairs, List.mem_map, List.mem_range] at hp
      obtain ⟨i', hi', rfl⟩ := hp
      have : (s + 1) * (i' + 1) ≤ (s + 1) * n := Nat.mul_le_mul_left _ hi'
      simp only; rw [Nat.mul_add] at this; omega
    rw [run_setC_other _ t2 M1 a hnot]
    have hnot2 : ∀ p ∈ expandPairs s n, p.1.2 ≠ a := by
      intro p hp
      simp only [expandPairs, List.mem_map, List.mem_reverse, List.mem_range] at hp
      obtain ⟨b, hb, rfl⟩ := hp
      simp only
      have hbs : b / s < n := by
        rw [Nat.div_lt_iff_lt_mul hs]; rw [Nat.mul_comm]; exact hb
      have : b % s < s := Nat.mod_lt _ hs
      have e := Nat.div_add_mod b s
      have : (s + 1) * (b / s + 1) ≤ (s + 1) * n := Nat.mul_le_mul_left _ hbs
      intro h
      rw [Nat.mul_add] at this
      have e2 : (s + 1) * (b / s) = s * (b / s) + b / s := by ring
      omega
    show Circuit.run (copyC (expandPairs s n) : Circuit (Word w)) t1 (loadRecs x) a = _
    rw [run_copyC_other _ t1 _ a hnot2]
    exact loadRecs_high _ _ (by nlinarith)
abbrev compressC (w s n : ℕ) : Circuit (Word w) := copyC (compressPairs s n)
theorem compressC_cost (w s n : ℕ) : (compressC w s n).cost = 2 * (s * n) := by
  rw [compressC, copyC_cost, compressPairs_length]
theorem readRecs_compressC {w s n : ℕ} (hs : 0 < s) (t : (compressC w s n).Tape)
    (M : ℕ → Word w) :
    readRecs w s n 0 (Circuit.run (compressC w s n) t M) =
      fun i j => readRecs w (s + 1) n 0 M i j.succ := by
  funext i j
  unfold readRecs
  set a := s * i + j
  have ha : a < s * n := mul_lt_of i.2 j.2
  have has : a / s = i := (divmod (d := s) (q := i) (r := j) j.2).1
  have hmem : (⟨(a + a / s + 1, a), by show a + a / s + 1 ≠ a; generalize a / s = q; omega⟩ : CP) ∈ compressPairs s n := by
    simp only [compressPairs, List.mem_map, List.mem_range]
    exact ⟨a, ha, rfl⟩
  have := run_copyC_dst _ (compressPairs_safe s n) t M _ hmem
  simp only at this
  rw [zero_add, this, has, zero_add, Fin.val_succ]
  congr 1
  simp only [a]; ring
end OptShuffleAux
end
section
namespace PerfORAM
open OblivCircuit Circ
variable {w : ℕ}
theorem writeRecs_apply_in {s n : ℕ} (mem : ℕ → Word w) (S : ℕ) (y : Fin n → Rec w s) (i : Fin n) (j : Fin s) :
    writeRecs mem S y (S + s * i + j) = y i j := by
  have hj := j.2
  have hi := i.2
  have hlt : s * (i : ℕ) + j < s * n := by nlinarith
  unfold writeRecs
  rw [dif_pos (by omega)]
  have hs : 0 < s := by omega
  have e1 : (S + s * i + j - S) / s = i := by
    rw [show S + s * i + j - S = j + s * i by omega, Nat.add_mul_div_left _ _ hs, Nat.div_eq_of_lt hj]; simp
  have e2 : (S + s * i + j - S) % s = j := by
    rw [show S + s * i + j - S = j + s * i by omega, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hj]
  have key : ∀ (p : Fin n) (q : Fin s), p = i → q = j → y p q = y i j := by
    rintro _ _ rfl rfl; rfl
  exact key _ _ (Fin.ext e1) (Fin.ext e2)
theorem writeRecs_apply_out {s n : ℕ} (mem : ℕ → Word w) (S : ℕ) (y : Fin n → Rec w s) (a : ℕ)
    (h : a < S ∨ S + s * n ≤ a) : writeRecs mem S y a = mem a := by
  unfold writeRecs; rw [dif_neg (by omega)]
noncomputable def RunD {W : Type} (c : Circuit W) (mem : ℕ → W) : PMF (ℕ → W) :=
  (PMF.uniformOfFintype c.Tape).map fun t => Circuit.run c t mem
theorem uniform_prod_bind {A B : Type} [Fintype A] [Nonempty A] [Fintype B] [Nonempty B] :
    PMF.uniformOfFintype (A × B) =
      (PMF.uniformOfFintype A).bind fun a => (PMF.uniformOfFintype B).map fun b => (a, b) := by
  classical
  ext ⟨a, b⟩
  rw [PMF.bind_apply, tsum_fintype, Finset.sum_eq_single a]
  · rw [PMF.map_apply, tsum_fintype, Finset.sum_eq_single b]
    · simp [Fintype.card_prod, ENNReal.mul_inv]
    · intro b' _ hb; simp [Ne.symm hb]
    · simp
  · intro a' _ ha
    rw [PMF.map_apply, tsum_fintype]
    simp [Ne.symm ha]
  · simp
theorem RunD_append {W : Type} (c₁ c₂ : Circuit W) (mem : ℕ → W) :
    RunD (c₁ ++ c₂) mem = (RunD c₁ mem).bind (RunD c₂) := by
  unfold RunD
  have : (fun t => Circuit.run (c₁ ++ c₂) t mem) =
      (fun p : c₁.Tape × c₂.Tape => Circuit.run c₂ p.2 (Circuit.run c₁ p.1 mem)) ∘ tapeAppend c₁ c₂ := by
    funext t; exact run_append c₁ c₂ t mem
  rw [this, map_uniform_equiv, uniform_prod_bind, PMF.map_bind, PMF.bind_map]
  congr 1; funext t₁
  rw [PMF.map_comp]; rfl
theorem RunD_det {W : Type} (c : Circuit W) (mem : ℕ → W) (m' : ℕ → W)
    (h : ∀ t, Circuit.run c t mem = m') : RunD c mem = PMF.pure m' := by
  unfold RunD
  have : (fun t => Circuit.run c t mem) = fun _ => m' := funext h
  rw [this]; exact PMF.map_const ..
end PerfORAM
end
section
namespace PerfORAM.MP
open OblivCircuit Finset OptShuffleAux
variable {w : ℕ}
theorem prefix_marks {n r : ℕ} (P : Fin n → Bool) (hP : ∀ i j : Fin n, i ≤ j → P j = true → P i = true)
    (hc : cntT P = r) (i : Fin n) : P i = decide (i.val < r) := by
  unfold cntT at hc
  by_cases hi : P i = true
  · rw [hi]; symm; rw [decide_eq_true_eq]
    have : (Finset.Iic i) ⊆ univ.filter (fun j => P j = true) := by
      intro j hj; simp only [mem_filter, mem_univ, true_and]; exact hP j i (Finset.mem_Iic.1 hj) hi
    have h1 := Finset.card_le_card this
    rw [Fin.card_Iic] at h1; omega
  · simp only [Bool.not_eq_true] at hi
    rw [hi]; symm; rw [decide_eq_false_iff_not]
    intro hlt
    have : univ.filter (fun j => P j = true) ⊆ Finset.Iio i := by
      intro j hj; simp only [mem_filter, mem_univ, true_and] at hj
      rw [Finset.mem_Iio]
      by_contra hji; push_neg at hji
      have := hP i j hji hj; rw [hi] at this; exact Bool.false_ne_true this
    have h1 := Finset.card_le_card this
    rw [Fin.card_Iio] at h1; omega
theorem card_markL_tape (s S Z n1 : ℕ) (hZ : Z < S) : ∀ (k i : ℕ),
    Fintype.card (markL (w := w) s S Z n1 hZ i k).Tape = k.factorial
  | 0, i => rfl
  | k + 1, i => by
    show Fintype.card (Fin (k + 1) × (markL (w := w) s S Z n1 hZ (i + 1) k).Tape) = _
    rw [Fintype.card_prod, Fintype.card_fin, card_markL_tape s S Z n1 hZ k (i + 1), Nat.factorial_succ]
theorem card_balanced (k r : ℕ) (h : r ≤ k) :
    (univ.filter fun B : Fin k → Bool => cntT B = r).card * (r.factorial * (k - r).factorial) =
      k.factorial := by
  classical
  have hZ : 0 < 1 := Nat.one_pos
  have hfib := fib (w := 0) 0 1 0 r hZ k 0 0 (by omega)
  have hcard := card_markL_tape (w := 0) 0 1 0 r hZ k 0
  rw [← hcard, ← Finset.card_univ]
  rw [Finset.card_eq_sum_card_fiberwise (f := bitsV (w := 0) 0 1 0 r hZ 0 k 0)
    (t := univ) (fun _ _ => mem_univ _)]
  rw [← Finset.sum_filter_add_sum_filter_not univ (fun B : Fin k → Bool => cntT B = r)]
  rw [Finset.sum_eq_zero (s := univ.filter fun B => ¬ cntT B = r) (fun B hB => by
    simp only [mem_filter, mem_univ, true_and] at hB
    have := hfib B; simp only [Nat.sub_zero] at this; rw [this, if_neg hB])]
  rw [Finset.sum_congr rfl (g := fun _ => r.factorial * (k - r).factorial) (fun B hB => by
    simp only [mem_filter, mem_univ, true_and] at hB
    have := hfib B; simp only [Nat.sub_zero] at this; rw [this, if_pos hB])]
  simp
theorem bisect_uniform (n₁ n₂ : ℕ) (σ : (Fin (n₁ + n₂) → Bool) → Equiv.Perm (Fin (n₁ + n₂)))
    (hσ : ∀ A : Fin (n₁ + n₂) → Bool, cntT A = n₁ → ∀ i, A (σ A i) = decide (i.val < n₁))
    (hne : (univ.filter fun B : Fin (n₁ + n₂) → Bool => cntT B = n₁).Nonempty) :
    (PMF.uniformOfFinset _ hne).bind (fun A => (PMF.uniformOfFintype (Equiv.Perm (Fin n₁))).bind
      fun π₁ => (PMF.uniformOfFintype (Equiv.Perm (Fin n₂))).map fun π₂ =>
        σ A * OptShuffle.blockPerm π₁ π₂) =
      PMF.uniformOfFintype (Equiv.Perm (Fin (n₁ + n₂))) := by
  classical
  set bal := univ.filter fun B : Fin (n₁ + n₂) → Bool => cntT B = n₁
  let G : (Fin (n₁ + n₂) → Bool) × (Equiv.Perm (Fin n₁) × Equiv.Perm (Fin n₂)) → Equiv.Perm (Fin (n₁ + n₂)) :=
    fun x => σ x.1 * OptShuffle.blockPerm x.2.1 x.2.2
  have hU : (univ : Finset (Equiv.Perm (Fin n₁) × Equiv.Perm (Fin n₂))).Nonempty := univ_nonempty
  have hSx : (bal ×ˢ (univ : Finset (Equiv.Perm (Fin n₁) × Equiv.Perm (Fin n₂)))).Nonempty := hne.product hU
  have hlhs : (PMF.uniformOfFinset _ hne).bind (fun A => (PMF.uniformOfFintype (Equiv.Perm (Fin n₁))).bind
      fun π₁ => (PMF.uniformOfFintype (Equiv.Perm (Fin n₂))).map fun π₂ =>
        σ A * OptShuffle.blockPerm π₁ π₂) = (PMF.uniformOfFinset _ hSx).map G := by
    rw [uniform_product bal univ hne hU, PMF.map_bind]
    congr 1; funext A
    have e2 : PMF.uniformOfFinset (univ : Finset (Equiv.Perm (Fin n₁) × Equiv.Perm (Fin n₂))) hU =
        PMF.uniformOfFintype _ := rfl
    rw [PMF.map_comp, e2, PerfORAM.uniform_prod_bind, PMF.map_bind]
    congr 1; funext π₁; rw [PMF.map_comp]; rfl
  rw [hlhs]
  have hA : ∀ x ∈ bal ×ˢ (univ : Finset (Equiv.Perm (Fin n₁) × Equiv.Perm (Fin n₂))),
      ∀ j, x.1 j = decide (((G x).symm j).val < n₁) := by
    intro x hx j
    simp only [mem_product, bal, mem_filter, mem_univ, true_and, and_true] at hx
    obtain ⟨i, rfl⟩ := (G x).surjective j
    rw [Equiv.symm_apply_apply]
    show x.1 (σ x.1 (OptShuffle.blockPerm x.2.1 x.2.2 i)) = _
    rw [hσ x.1 hx]
    refine Fin.addCases (fun i => ?_) (fun i => ?_) i
    · rw [blockPerm_castAdd]; simp [Fin.castAdd]
    · rw [blockPerm_natAdd]; simp [Fin.natAdd]
  have hinj : Set.InjOn G ↑(bal ×ˢ (univ : Finset (Equiv.Perm (Fin n₁) × Equiv.Perm (Fin n₂)))) := by
    intro x hx y hy hxy
    have e1 : x.1 = y.1 := by
      funext j; rw [hA x hx j, hA y hy j, hxy]
    have e2 : OptShuffle.blockPerm x.2.1 x.2.2 = OptShuffle.blockPerm y.2.1 y.2.2 := by
      have : σ x.1 * OptShuffle.blockPerm x.2.1 x.2.2 = σ x.1 * OptShuffle.blockPerm y.2.1 y.2.2 := by
        have h' := hxy; simp only [G] at h'; rw [h', e1]
      exact mul_left_cancel this
    have e3 : x.2.1 = y.2.1 := by
      ext i
      have := congrArg (fun p => (p (Fin.castAdd n₂ i) : ℕ)) e2
      simpa [blockPerm_castAdd] using this
    have e4 : x.2.2 = y.2.2 := by
      ext i
      have := congrArg (fun p => (p (Fin.natAdd n₁ i) : ℕ)) e2
      simpa [blockPerm_natAdd] using this
    exact Prod.ext e1 (Prod.ext e3 e4)
  have hcardSx : (bal ×ˢ (univ : Finset (Equiv.Perm (Fin n₁) × Equiv.Perm (Fin n₂)))).card =
      Fintype.card (Equiv.Perm (Fin (n₁ + n₂))) := by
    rw [Finset.card_product, Finset.card_univ, Fintype.card_prod, Fintype.card_perm, Fintype.card_perm,
      Fintype.card_perm, Fintype.card_fin, Fintype.card_fin, Fintype.card_fin]
    have := card_balanced (n₁ + n₂) n₁ (by omega)
    rw [show n₁ + n₂ - n₁ = n₂ by omega] at this
    rw [← this]
  have himage : (bal ×ˢ (univ : Finset (Equiv.Perm (Fin n₁) × Equiv.Perm (Fin n₂)))).image G = univ := by
    apply Finset.eq_univ_of_card
    rw [Finset.card_image_of_injOn hinj, hcardSx]
  have := map_uniform_const_fiber _ hSx G (univ : Finset (Equiv.Perm (Fin (n₁ + n₂)))) univ_nonempty 1
    (fun _ _ => mem_univ _) (by
      intro π _
      rw [Finset.card_eq_one]
      have hπ : π ∈ (bal ×ˢ (univ : Finset (Equiv.Perm (Fin n₁) × Equiv.Perm (Fin n₂)))).image G := by
        rw [himage]; exact mem_univ _
      obtain ⟨x, hx, hGx⟩ := Finset.mem_image.1 hπ
      refine ⟨x, ?_⟩
      ext y
      simp only [mem_filter, mem_singleton]
      constructor
      · rintro ⟨hy, hGy⟩; exact hinj hy hx (hGy.trans hGx.symm)
      · rintro rfl; exact ⟨hx, hGx⟩)
  exact this
end PerfORAM.MP
end
section
set_option autoImplicit false
namespace OblivRAMLib2.SecXComb
theorem pmf_eq_of_const {α : Type*} [Fintype α] (P : α → Prop) (p q : PMF α)
    (hp1 : ∀ a b, P a → P b → p a = p b) (hp0 : ∀ a, ¬ P a → p a = 0)
    (hq1 : ∀ a b, P a → P b → q a = q b) (hq0 : ∀ a, ¬ P a → q a = 0) : p = q := by
  classical
  by_cases hex : ∃ a0, P a0
  · obtain ⟨a0, ha0⟩ := hex
    have sp : ∑ a, p a = ((Finset.univ.filter P).card : ENNReal) * p a0 := by
      rw [← Finset.sum_filter_add_sum_filter_not Finset.univ P]
      rw [Finset.sum_congr rfl (fun a ha => hp1 a a0 (Finset.mem_filter.mp ha).2 ha0),
        Finset.sum_congr rfl (fun a ha => hp0 a (Finset.mem_filter.mp ha).2)]
      simp
    have sq : ∑ a, q a = ((Finset.univ.filter P).card : ENNReal) * q a0 := by
      rw [← Finset.sum_filter_add_sum_filter_not Finset.univ P]
      rw [Finset.sum_congr rfl (fun a ha => hq1 a a0 (Finset.mem_filter.mp ha).2 ha0),
        Finset.sum_congr rfl (fun a ha => hq0 a (Finset.mem_filter.mp ha).2)]
      simp
    have p1 : ∑ a, p a = 1 := by have := p.tsum_coe; rwa [tsum_fintype] at this
    have q1 : ∑ a, q a = 1 := by have := q.tsum_coe; rwa [tsum_fintype] at this
    have hc0 : ((Finset.univ.filter P).card : ENNReal) ≠ 0 := by
      have : a0 ∈ Finset.univ.filter P := by simp [ha0]
      exact_mod_cast (Finset.card_pos.mpr ⟨a0, this⟩).ne'
    have hct : ((Finset.univ.filter P).card : ENNReal) ≠ ⊤ := ENNReal.natCast_ne_top _
    have e : p a0 = q a0 := by
      have := (sp.symm.trans p1).trans (sq.symm.trans q1).symm
      exact (ENNReal.mul_right_inj hc0 hct).mp this
    ext a
    by_cases ha : P a
    · rw [hp1 a a0 ha ha0, hq1 a a0 ha ha0, e]
    · rw [hp0 a ha, hq0 a ha]
  · push Not at hex
    exfalso
    have p1 : ∑ a, p a = 1 := by have := p.tsum_coe; rwa [tsum_fintype] at this
    rw [Finset.sum_eq_zero (fun a _ => hp0 a (hex a))] at p1
    exact zero_ne_one p1
theorem map_apply_inj {α β : Type*} (p : PMF α) (f : α → β) (hf : Function.Injective f) (a : α) :
    (p.map f) (f a) = p a := by
  rw [PMF.map_apply]
  rw [tsum_eq_single a]
  · simp
  · intro b hb; simp [hf.ne hb, Ne.symm (hf.ne hb)]
theorem map_apply_not_range {α β : Type*} (p : PMF α) (f : α → β) (b : β)
    (hb : ∀ a, f a ≠ b) : (p.map f) b = 0 := by
  rw [PMF.map_apply]
  exact ENNReal.tsum_eq_zero.mpr fun a => by simp [Ne.symm (hb a)]
theorem uniform_map_inj_apply {α β : Type*} [Fintype α] [Nonempty α] (f : α → β)
    (hf : Function.Injective f) (a : α) :
    ((PMF.uniformOfFintype α).map f) (f a) = ((Fintype.card α : ENNReal))⁻¹ := by
  rw [map_apply_inj _ f hf, PMF.uniformOfFintype_apply]
noncomputable def seqSub : ℕ → ℕ → PMF (List Bool)
  | 0, _ => PMF.pure []
  | m + 1, c => (PMF.uniformOfFintype (Fin (m + 1))).bind fun x =>
      (seqSub m (if x.val < c then c - 1 else c)).map (fun l => decide (x.val < c) :: l)
def VL (m c : ℕ) (l : List Bool) : Prop := l.length = m ∧ l.count true = c
theorem map_cons_apply {α : Type*} [DecidableEq α] (p : PMF (List α)) (a b : α) (l : List α) :
    (p.map (fun l => a :: l)) (b :: l) = if a = b then p l else 0 := by
  split_ifs with h
  · subst h; exact map_apply_inj p _ (fun x y hxy => List.cons_injective hxy) l
  · exact map_apply_not_range _ _ _ (fun l' e => h (List.cons.inj e).1)
theorem map_cons_nil {α : Type*} (p : PMF (List α)) (a : α) :
    (p.map (fun l => a :: l)) [] = 0 :=
  map_apply_not_range _ _ _ (fun l' e => List.cons_ne_nil _ _ e)
theorem card_lt (m c : ℕ) (hc : c ≤ m) :
    (Finset.univ.filter fun x : Fin m => x.val < c).card = c := by
  rw [Fin.card_filter_val_lt]; omega
theorem card_ge (m c : ℕ) (hc : c ≤ m) :
    (Finset.univ.filter fun x : Fin m => ¬ x.val < c).card = m - c := by
  have := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset (Fin m)))
    (fun x : Fin m => x.val < c)
  rw [card_lt m c hc] at this; simp only [Finset.card_univ, Fintype.card_fin] at this; omega
instance instFlatX3 (m c : ℕ) (l : List Bool) : Decidable (VL m c l) := by unfold VL; infer_instance
theorem ennreal_key (a b c d : ℕ) (ha : a ≠ 0) (hb : b ≠ 0) (hd : d ≠ 0)
    (h : d * a = b * c) : (a : ENNReal) * (b : ENNReal)⁻¹ * (c : ENNReal)⁻¹ = (d : ENNReal)⁻¹ := by
  have hc : c ≠ 0 := by
    rintro rfl; simp at h; omega
  apply ENNReal.eq_inv_of_mul_eq_one_left
  have h' : (d : ENNReal) * a = b * c := by exact_mod_cast h
  calc (a : ENNReal) * (b : ENNReal)⁻¹ * (c : ENNReal)⁻¹ * d
      = ((d : ENNReal) * a) * ((b : ENNReal)⁻¹ * (c : ENNReal)⁻¹) := by ring
    _ = ((b : ENNReal) * (b : ENNReal)⁻¹) * ((c : ENNReal) * (c : ENNReal)⁻¹) := by rw [h']; ring
    _ = 1 := by
      rw [ENNReal.mul_inv_cancel (by exact_mod_cast hb) (ENNReal.natCast_ne_top _),
        ENNReal.mul_inv_cancel (by exact_mod_cast hc) (ENNReal.natCast_ne_top _), one_mul]
theorem seqSub_apply : ∀ (m c : ℕ), c ≤ m → ∀ l : List Bool,
    seqSub m c l = if VL m c l then ((m.choose c : ENNReal))⁻¹ else 0 := by
  intro m
  induction m with
  | zero =>
    intro c hc l
    obtain rfl : c = 0 := by omega
    cases l with
    | nil => simp [seqSub, VL]
    | cons b l => simp [seqSub, VL]
  | succ m ih =>
    intro c hc l
    cases l with
    | nil =>
      simp only [seqSub, PMF.bind_apply, map_cons_nil, mul_zero, tsum_zero]
      simp [VL]
    | cons b l =>
      simp only [seqSub, PMF.bind_apply, map_cons_apply, PMF.uniformOfFintype_apply,
        Fintype.card_fin, tsum_fintype]
      cases b with
      | true =>
        have e1 : ∀ x : Fin (m + 1), (if decide (x.val < c) = true then
            seqSub m (if x.val < c then c - 1 else c) l else 0) =
            if x.val < c then seqSub m (c - 1) l else 0 := by
          intro x; by_cases h : x.val < c <;> simp [h]
        simp only [e1, mul_ite, mul_zero]
        rw [← Finset.sum_filter, Finset.sum_const, card_lt (m + 1) c hc, nsmul_eq_mul]
        by_cases hc0 : c = 0
        · subst hc0; simp [VL]
        rw [ih (c - 1) (by omega)]
        by_cases hv : VL m (c - 1) l
        · have hv' : VL (m + 1) c (true :: l) := by
            obtain ⟨h1, h2⟩ := hv; refine ⟨by simp [h1], ?_⟩
            rw [List.count_cons_self]; omega
          rw [if_pos hv, if_pos hv']
          have key := Nat.add_one_mul_choose_eq m (c - 1)
          rw [show c - 1 + 1 = c from by omega] at key
          rw [← mul_assoc]
          push_cast
          have := ennreal_key c (m + 1) (m.choose (c - 1)) ((m + 1).choose c) hc0 (by omega)
            (Nat.choose_pos (by omega)).ne' (by rw [mul_comm]; linarith [key])
          push_cast at this
          exact this
        · have hv' : ¬ VL (m + 1) c (true :: l) := by
            rintro ⟨h1, h2⟩; apply hv
            refine ⟨by simpa using h1, ?_⟩
            rw [List.count_cons_self] at h2; omega
          rw [if_neg hv, if_neg hv']; simp
      | false =>
        have e1 : ∀ x : Fin (m + 1), (if decide (x.val < c) = false then
            seqSub m (if x.val < c then c - 1 else c) l else 0) =
            if ¬ x.val < c then seqSub m c l else 0 := by
          intro x; by_cases h : x.val < c <;> simp [h]
        simp only [e1, mul_ite, mul_zero]
        rw [← Finset.sum_filter, Finset.sum_const, card_ge (m + 1) c hc, nsmul_eq_mul]
        by_cases hcm : c = m + 1
        · subst hcm
          have : ¬ VL (m + 1) (m + 1) (false :: l) := by
            rintro ⟨h1, h2⟩
            have := List.count_le_length (a := true) (l := l)
            simp at h1 h2; omega
          simp [this]
        rw [ih c (by omega)]
        by_cases hv : VL m c l
        · have hv' : VL (m + 1) c (false :: l) := by
            obtain ⟨h1, h2⟩ := hv; exact ⟨by simp [h1], by simpa using h2⟩
          rw [if_pos hv, if_pos hv']
          have key := Nat.choose_mul_succ_eq m c
          rw [← mul_assoc]
          have := ennreal_key (m + 1 - c) (m + 1) (m.choose c) ((m + 1).choose c) (by omega)
            (by omega) (Nat.choose_pos (by omega)).ne' (by rw [← key]; ring)
          push_cast at this ⊢
          exact this
        · have hv' : ¬ VL (m + 1) c (false :: l) := by
            rintro ⟨h1, h2⟩; exact hv ⟨by simpa using h1, by simpa using h2⟩
          rw [if_neg hv, if_neg hv']; simp
end OblivRAMLib2.SecXComb
end
section
set_option autoImplicit false
namespace SmallX.PORP
open OblivRAMLib2.SecXComb
noncomputable def uN (m : ℕ) : PMF ℕ :=
  if h : 0 < m then (@PMF.uniformOfFintype (Fin m) _ ⟨⟨0, h⟩⟩).map Fin.val else PMF.pure 0
theorem uN_eq (m : ℕ) [Nonempty (Fin m)] : uN m = (PMF.uniformOfFintype (Fin m)).map Fin.val := by
  have h : 0 < m := Fin.pos'
  unfold uN; rw [dif_pos h]
theorem uN_divmod (a b : ℕ) (ha : 0 < a) (hb : 0 < b) {α : Type} (F : ℕ → ℕ → PMF α) :
    (uN (a * b)).bind (fun ρ => F (ρ % a) (ρ / a)) =
      (uN a).bind (fun x => (uN b).bind (fun y => F x y)) := by
  have : Nonempty (Fin a) := ⟨⟨0, ha⟩⟩
  have : Nonempty (Fin b) := ⟨⟨0, hb⟩⟩
  have : Nonempty (Fin (b * a)) := ⟨⟨0, Nat.mul_pos hb ha⟩⟩
  have e1 : uN (a * b) = (PMF.uniformOfFintype (Fin b × Fin a)).map
      (fun p => p.2.val + a * p.1.val) := by
    rw [Nat.mul_comm, uN_eq, ← OblivRAMLib.uniform_map_equiv finProdFinEquiv, PMF.map_comp]
    rfl
  rw [e1, PMF.bind_map, OblivRAMLib.uniform_prod, PMF.bind_bind, uN_eq a, uN_eq b, PMF.bind_map]
  simp only [PMF.bind_map, Function.comp_def]
  rw [PMF.bind_comm]
  congr 1; funext x; congr 1; funext y
  rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt x.2, Nat.add_mul_div_left _ _ ha,
    Nat.div_eq_of_lt x.2, zero_add]
theorem seqSub_succ' (m c : ℕ) : seqSub (m + 1) c = (uN (m + 1)).bind (fun x =>
    (seqSub m (if x < c then c - 1 else c)).map (fun l => decide (x < c) :: l)) := by
  rw [uN_eq, PMF.bind_map]; rfl
def pat : ℕ → ℕ → ℕ → ℕ → List Bool × ℕ
  | _, 0, c, _ => ([], c)
  | r, B + 1, c, ρ =>
    ((decide (ρ % r < c)) :: (pat (r - 1) B (if ρ % r < c then c - 1 else c) (ρ / r)).1,
      (pat (r - 1) B (if ρ % r < c then c - 1 else c) (ρ / r)).2)
theorem uN_one : uN 1 = PMF.pure 0 := by
  rw [uN_eq]; ext x; simp [PMF.map_apply, Fin.fin_one_eq_zero]
theorem pat_law : ∀ (B r c : ℕ), B ≤ r →
    (uN (r.descFactorial B)).bind (fun ρ => (seqSub (r - B) (pat r B c ρ).2).map
      (fun l => (pat r B c ρ).1 ++ l)) = seqSub r c
  | 0, r, c, _ => by
    simp only [Nat.descFactorial_zero, uN_one, PMF.pure_bind, pat, List.nil_append, Nat.sub_zero,
      ]; exact PMF.map_id _
  | B + 1, r, c, h => by
    obtain ⟨r', rfl⟩ : ∃ r', r = r' + 1 := ⟨r - 1, by omega⟩
    have hpos : 0 < r'.descFactorial B := Nat.descFactorial_pos.2 (by omega)
    rw [Nat.succ_descFactorial_succ]
    have := uN_divmod (r' + 1) (r'.descFactorial B) (by omega) hpos (fun x y =>
      (seqSub (r' + 1 - (B + 1)) (pat r' B (if x < c then c - 1 else c) y).2).map
        (fun l => (decide (x < c) :: (pat r' B (if x < c then c - 1 else c) y).1) ++ l))
    simp only [pat, Nat.add_sub_cancel] at this ⊢
    rw [this, seqSub_succ']
    congr 1; funext x
    rw [← pat_law B r' (if x < c then c - 1 else c) (by omega), PMF.map_bind]
    congr 1; funext y
    rw [PMF.map_comp, show r' + 1 - (B + 1) = r' - B by omega]
    rfl
theorem count_ofFn : ∀ (N : ℕ) (A : Fin N → Bool),
    (List.ofFn A).count true = PerfORAM.MP.cntT A
  | 0, A => by simp [PerfORAM.MP.cntT]
  | N + 1, A => by
    rw [List.ofFn_succ, List.count_cons, count_ofFn N]
    unfold PerfORAM.MP.cntT
    rw [Finset.card_filter, Finset.card_filter, Fin.sum_univ_succ]
    cases A 0 <;> simp [add_comm]
def toF (N : ℕ) (l : List Bool) : Fin N → Bool := fun i => l.getD i false
theorem card_bal (N c : ℕ) (hc : c ≤ N) :
    (Finset.univ.filter fun A : Fin N → Bool => PerfORAM.MP.cntT A = c).card = N.choose c := by
  have h1 := PerfORAM.MP.card_balanced N c hc
  have h2 := Nat.choose_mul_factorial_mul_factorial hc
  have hp : 0 < c.factorial * (N - c).factorial := Nat.mul_pos (Nat.factorial_pos _) (Nat.factorial_pos _)
  rw [mul_assoc] at h2
  exact Nat.eq_of_mul_eq_mul_right hp (h1.trans h2.symm)
theorem seqSub_fun (N c : ℕ) (hc : c ≤ N)
    (hne : (Finset.univ.filter fun A : Fin N → Bool => PerfORAM.MP.cntT A = c).Nonempty) :
    (seqSub N c).map (toF N) = PMF.uniformOfFinset _ hne := by
  classical
  ext A
  rw [PMF.map_apply, tsum_eq_single (List.ofFn A)]
  · have hA : toF N (List.ofFn A) = A := by
      funext i; simp [toF]
    rw [if_pos hA.symm, seqSub_apply N c hc]
    have hv : VL N c (List.ofFn A) ↔ PerfORAM.MP.cntT A = c := by
      unfold VL; rw [List.length_ofFn, count_ofFn]; simp
    by_cases h : PerfORAM.MP.cntT A = c
    · rw [if_pos (hv.2 h), PMF.uniformOfFinset_apply_of_mem (hs := hne) (Finset.mem_filter.2 ⟨Finset.mem_univ A, h⟩), card_bal N c hc]
    · rw [if_neg (fun h' => h (hv.1 h')), PMF.uniformOfFinset_apply_of_notMem (hs := hne) (a := A) (fun hm => h (Finset.mem_filter.1 hm).2)]
  · intro l hl
    split_ifs with h
    · rw [seqSub_apply N c hc, if_neg]
      intro hv
      apply hl
      subst h
      apply List.ext_getElem (by rw [List.length_ofFn, hv.1])
      intro i h1 h2
      simp [toF, List.getElem?_eq_getElem h1]
    · rfl
def bpC {n₁ n₂ N : ℕ} (h : n₁ + n₂ = N) (π₁ : Equiv.Perm (Fin n₁)) (π₂ : Equiv.Perm (Fin n₂)) :
    Equiv.Perm (Fin N) := (finCongr h).permCongr (OptShuffle.blockPerm π₁ π₂)
theorem bpC_lt {n₁ n₂ N : ℕ} (h : n₁ + n₂ = N) (π₁ : Equiv.Perm (Fin n₁)) (π₂ : Equiv.Perm (Fin n₂))
    (i : Fin N) (hi : i.val < n₁) : (bpC h π₁ π₂ i).val = (π₁ ⟨i.val, hi⟩).val := by
  subst h
  obtain ⟨i, hi'⟩ := i
  simp only [bpC, Equiv.permCongr_apply, finCongr_refl, Equiv.refl_symm, Equiv.refl_apply]
  have := OptShuffleAux.blockPerm_castAdd π₁ π₂ ⟨i, hi⟩
  simp only [Fin.castAdd_mk] at this
  rw [this]; rfl
theorem bpC_ge {n₁ n₂ N : ℕ} (h : n₁ + n₂ = N) (π₁ : Equiv.Perm (Fin n₁)) (π₂ : Equiv.Perm (Fin n₂))
    (i : Fin N) (hi : n₁ ≤ i.val) :
    (bpC h π₁ π₂ i).val = n₁ + (π₂ ⟨i.val - n₁, by have := i.2; omega⟩).val := by
  subst h
  obtain ⟨i, hi'⟩ := i
  simp only at hi
  simp only [bpC, Equiv.permCongr_apply, finCongr_refl, Equiv.refl_symm, Equiv.refl_apply]
  have := OptShuffleAux.blockPerm_natAdd π₁ π₂ ⟨i - n₁, by omega⟩
  have e : (Fin.natAdd n₁ ⟨i - n₁, by omega⟩ : Fin (n₁ + n₂)) = ⟨i, hi'⟩ := Fin.ext (by simp; omega)
  rw [e] at this
  rw [this]; rfl
theorem bisect_cast (n₁ n₂ N : ℕ) (h : n₁ + n₂ = N) (σ : (Fin N → Bool) → Equiv.Perm (Fin N))
    (hσ : ∀ A : Fin N → Bool, PerfORAM.MP.cntT A = n₁ → ∀ i, A (σ A i) = decide (i.val < n₁))
    (hne : (Finset.univ.filter fun B : Fin N → Bool => PerfORAM.MP.cntT B = n₁).Nonempty) :
    (PMF.uniformOfFinset _ hne).bind (fun A => (PMF.uniformOfFintype (Equiv.Perm (Fin n₁))).bind
      fun π₁ => (PMF.uniformOfFintype (Equiv.Perm (Fin n₂))).map fun π₂ => σ A * bpC h π₁ π₂) =
      PMF.uniformOfFintype (Equiv.Perm (Fin N)) := by
  subst h
  have e : ∀ (π₁ : Equiv.Perm (Fin n₁)) (π₂ : Equiv.Perm (Fin n₂)), bpC rfl π₁ π₂ = OptShuffle.blockPerm π₁ π₂ := by
    intro π₁ π₂; ext i; simp [bpC]
  simp only [e]
  exact PerfORAM.MP.bisect_uniform n₁ n₂ σ hσ hne
end SmallX.PORP
end
section
set_option autoImplicit false
namespace SmallX.PORP
open OblivCircuit OptCompactLib SmallX.Pack SmallX.PSort OblivRAMLib2.SecXComb
variable {w : ℕ}
def wrF (b B base N : ℕ) (v : Fin N → ℕ) (mem : ℕ → Word w) : ℕ → Word w := fun x =>
  if base ≤ x ∧ (x - base) * B < N then
    ⟨pk b B (fun r => if h : r < B ∧ (x - base) * B + r < N then v ⟨_, h.2⟩ else 0) % 2 ^ w,
      Nat.mod_lt _ (Nat.two_pow_pos w)⟩
  else mem x
theorem pk_congr (b : ℕ) : ∀ (B : ℕ) (f g : ℕ → ℕ), (∀ r < B, f r = g r) → pk b B f = pk b B g
  | 0, _, _, _ => rfl
  | B + 1, f, g, h => by
    simp only [pk]; rw [pk_congr b B f g (fun r hr => h r (by omega)), h B (by omega)]
theorem pk_mod_w (b B : ℕ) (hbw : b * B ≤ w) (f : ℕ → ℕ) : pk b B f % 2 ^ w = pk b B f :=
  Nat.mod_eq_of_lt (lt_of_lt_of_le (pk_lt _ _ _) (Nat.pow_le_pow_right (by norm_num) hbw))
theorem wrF_out (b B base N : ℕ) (v : Fin N → ℕ) (mem : ℕ → Word w) (x : ℕ)
    (hx : ¬ (base ≤ x ∧ (x - base) * B < N)) : wrF b B base N v mem x = mem x := by
  unfold wrF; rw [if_neg hx]
theorem pv_wrF (b B base N : ℕ) (hB : 0 < B) (hbw : b * B ≤ w) (v : Fin N → ℕ)
    (hv : ∀ e, v e < 2 ^ b) (mem : ℕ → Word w) : pv b B base N (wrF b B base N v mem) = v := by
  funext e
  unfold pv wrF
  have hmod : e.val % B < B := Nat.mod_lt _ hB
  have hdm : e.val / B * B + e.val % B = e.val := Nat.div_add_mod' _ _
  have hreg : base ≤ base + e.val / B ∧ (base + e.val / B - base) * B < N := by
    refine ⟨Nat.le_add_right _ _, ?_⟩; rw [Nat.add_sub_cancel_left]; exact lt_of_le_of_lt (Nat.div_mul_le_self _ _) e.2
  rw [if_pos hreg]
  simp only [pk_mod_w b B hbw]
  rw [ent_pk _ _ _ _ hmod]
  have hidx : (base + e.val / B - base) * B + e.val % B = e.val := by
    rw [Nat.add_sub_cancel_left]; exact hdm
  rw [dif_pos ⟨hmod, by rw [hidx]; exact e.2⟩]
  have : (⟨(base + e.val / B - base) * B + e.val % B, by rw [hidx]; exact e.2⟩ : Fin N) = e :=
    Fin.ext hidx
  rw [this]; exact Nat.mod_eq_of_lt (hv e)
def InRange (B N : ℕ) {M : ℕ} (g : PG M) : Prop := ∀ u ∈ g.us, u * B < N
theorem wr_pgC (b B base N : ℕ) (hB : 0 < B) (hbw : b * B ≤ w) (g : PG N) (hg : g.Local B)
    (hr : InRange B N g) (v : Fin N → ℕ) (hv : ∀ e, v e < 2 ^ b) (mem : ℕ → Word w) :
    runD (pgC b B base g) (wrF b B base N v mem) = wrF b B base N (cfold g.cs v) mem := by
  unfold pgC
  rw [@runD_opC_of_reads (Word w) ⟨⟨0, Nat.two_pow_pos w⟩⟩ _ _ _
    (fun m x hx => pgF_reads b B base hB g hg m x hx)]
  funext x
  by_cases hx : x ∈ pgL base g
  · rw [if_pos hx]
    obtain ⟨hx1, hx2⟩ := mem_pgL.1 hx
    unfold pgF
    apply Fin.ext
    conv_rhs => unfold wrF
    rw [if_pos ⟨hx1, hr _ hx2⟩]
    simp only [pv_wrF b B base N hB hbw v hv]
  · rw [if_neg hx]
    unfold wrF
    split_ifs with hreg
    · congr 2
      apply pk_congr
      intro r hrB
      split_ifs with h
      · symm; apply cfold_outside
        intro c hc
        have hl := hg c hc
        have hdiv : ((x - base) * B + r) / B = x - base := by
          rw [Nat.add_comm, Nat.add_mul_div_right _ _ hB, Nat.div_eq_of_lt h.1, zero_add]
        constructor
        · intro he; apply hx; rw [mem_pgL]; refine ⟨hreg.1, ?_⟩
          have := hl.1; rw [← he] at this; simp only at this; rwa [hdiv] at this
        · intro he; apply hx; rw [mem_pgL]; refine ⟨hreg.1, ?_⟩
          have := hl.2; rw [← he] at this; simp only at this; rwa [hdiv] at this
      · rfl
    · rfl
theorem wr_toC (b B base N : ℕ) (hB : 0 < B) (hbw : b * B ≤ w) :
    ∀ (gs : List (PG N)), (∀ g ∈ gs, g.Local B) → (∀ g ∈ gs, InRange B N g) →
    ∀ (v : Fin N → ℕ), (∀ e, v e < 2 ^ b) → ∀ (mem : ℕ → Word w),
    runD (toC b B base gs) (wrF b B base N v mem) = wrF b B base N (cfold (gs.flatMap PG.cs) v) mem
  | [], _, _, v, _, mem => rfl
  | g :: gs, hl, hr, v, hv, mem => by
    simp only [toC, List.flatMap_cons] at *
    rw [runD_append, cfold_append, wr_pgC b B base N hB hbw g (hl g List.mem_cons_self)
      (hr g List.mem_cons_self) v hv]
    exact wr_toC b B base N hB hbw gs (fun g' hg' => hl g' (List.mem_cons_of_mem _ hg'))
      (fun g' hg' => hr g' (List.mem_cons_of_mem _ hg')) _ (cfold_lt _ _ _ hv) _
theorem wr_psort (b β K base : ℕ) (hbw : b * 2 ^ β ≤ w) (v : Fin (2 ^ K) → ℕ)
    (hv : ∀ e, v e < 2 ^ b) (mem : ℕ → Word w) :
    runD (psortC b β K base) (wrF b (2 ^ β) base (2 ^ K) v mem) =
      wrF b (2 ^ β) base (2 ^ K) ((bitonicSort K).exec v) mem := by
  unfold psortC
  rw [wr_toC b _ base _ (Nat.two_pow_pos β) hbw _ (sort_local β K 0 (dvd_zero _))
    (fun g hg u hu => by simpa using sort_words β K 0 (dvd_zero _) g hg u hu) v hv,
    sort_cs β K 0 (by omega), shift_self]
  rfl
section RGate
variable {W : Type} [Inhabited W]
noncomputable def rgate (L : List ℕ) (hL : L.Nodup) (m : ℕ) (hm : 0 < m)
    (G : (ℕ → W) → Fin m → (ℕ → W)) : Gate W where
  k := L.length
  addr i := L.get i
  addr_inj := hL.injective_get
  m := m
  m_pos := hm
  f v ρ i := G (fun a => if h : a ∈ L then v ⟨L.idxOf a, List.idxOf_lt_length_iff.2 h⟩
      else default) ρ (L.get i)
theorem apply_rgate (L : List ℕ) (hL : L.Nodup) (m : ℕ) (hm : 0 < m)
    (G : (ℕ → W) → Fin m → (ℕ → W)) (mem : ℕ → W) (ρ : Fin m) :
    (rgate L hL m hm G).apply mem ρ = fun x => if x ∈ L then G (restrictL L mem) ρ x else mem x := by
  funext x
  unfold Gate.apply
  have hext : (fun a => if h : a ∈ L then (fun i => mem (L.get i))
      ⟨L.idxOf a, List.idxOf_lt_length_iff.2 h⟩ else default) = restrictL L mem := by
    funext a; unfold restrictL
    by_cases h : a ∈ L
    · simp only [h, dite_true, if_true, List.get_eq_getElem]
      rw [List.getElem_idxOf]
    · simp [h]
  by_cases hx : ∃ i, (rgate L hL m hm G).addr i = x
  · rw [dif_pos hx]
    have hspec := Classical.choose_spec hx
    have hxL : x ∈ L := by
      obtain ⟨i, hi⟩ := hx; rw [← hi]; exact List.get_mem L i
    rw [if_pos hxL]
    refine Eq.trans (congrArg (G _ ρ) hspec) ?_
    exact congrArg (fun F => G F ρ x) hext
  · rw [dif_neg hx]
    have hxL : x ∉ L := by
      intro hxL; apply hx
      obtain ⟨i, hi⟩ := List.get_of_mem hxL
      exact ⟨i, hi⟩
    rw [if_neg hxL]
theorem RunD_cons (g : Gate W) (c : Circuit W) (mem : ℕ → W) :
    PerfORAM.RunD (g :: c) mem = (@PMF.uniformOfFintype (Fin g.m) _ ⟨⟨0, g.m_pos⟩⟩).bind
      (fun ρ => PerfORAM.RunD c (g.apply mem ρ)) := by
  have : Nonempty (Fin g.m) := ⟨⟨0, g.m_pos⟩⟩
  unfold PerfORAM.RunD
  show PMF.map (fun t : Fin g.m × c.Tape => Circuit.run c t.2 (g.apply mem t.1))
    (PMF.uniformOfFintype (Fin g.m × c.Tape)) = _
  rw [PerfORAM.uniform_prod_bind, PMF.map_bind]
  congr 1; funext ρ; rw [PMF.map_comp]; rfl
end RGate
local instance instFlatX4 : Inhabited (Word w) := ⟨⟨0, Nat.two_pow_pos w⟩⟩
def low (b x : ℕ) : ℕ := x % 2 ^ (b - 1)
def tg (b y : ℕ) (a : Bool) : ℕ := low b y + (if a then 0 else 2 ^ (b - 1))
theorem pat_len : ∀ (B r c ρ : ℕ), (pat r B c ρ).1.length = B
  | 0, _, _, _ => rfl
  | B + 1, r, c, ρ => by simp only [pat, List.length_cons, pat_len B]
theorem pat_snd_le : ∀ (B r c ρ : ℕ), (pat r B c ρ).2 ≤ c
  | 0, _, _, _ => le_refl _
  | B + 1, r, c, ρ => by
    simp only [pat]
    refine le_trans (pat_snd_le B _ _ _) ?_
    split_ifs <;> omega
def mkG (b B base sc u r c0 : ℕ) (mem : ℕ → Word w) (ρ : Fin (r.descFactorial B)) : ℕ → Word w :=
  fun x =>
    if x = sc then ⟨(pat r B (if u = 0 then c0 else (mem sc).val) ρ.val).2 % 2 ^ w,
      Nat.mod_lt _ (Nat.two_pow_pos w)⟩
    else ⟨pk b B (fun i => tg b (ent b (mem (base + u)).val i)
      ((pat r B (if u = 0 then c0 else (mem sc).val) ρ.val).1.getD i false)) % 2 ^ w,
      Nat.mod_lt _ (Nat.two_pow_pos w)⟩
theorem nd2 (sc a : ℕ) (h : sc ≠ a) : [sc, a].Nodup := by simp [h]
noncomputable def mkGate (b B base sc c0 : ℕ) (hsc : ∀ u, sc ≠ base + u) (u r : ℕ) (hr : B ≤ r) :
    Gate (Word w) :=
  rgate [sc, base + u] (nd2 _ _ (hsc u)) (r.descFactorial B) (Nat.descFactorial_pos.2 hr)
    (mkG b B base sc u r c0)
theorem apply_mk (b B base sc c0 : ℕ) (hsc : ∀ u, sc ≠ base + u) (u r : ℕ) (hr : B ≤ r)
    (mem : ℕ → Word w) (ρ : Fin (r.descFactorial B)) :
    (mkGate b B base sc c0 hsc u r hr).apply mem ρ = fun x =>
      if x = sc ∨ x = base + u then mkG b B base sc u r c0 mem ρ x else mem x := by
  unfold mkGate; rw [apply_rgate]
  funext x
  simp only [List.mem_cons, List.not_mem_nil, or_false]
  split_ifs with h
  · unfold mkG restrictL; simp
  · rfl
noncomputable def markFrom (b B base sc c0 : ℕ) (hB : 0 < B) (hsc : ∀ u, sc ≠ base + u) :
    ℕ → ℕ → Circuit (Word w)
  | _, 0 => []
  | u, n + 1 => mkGate b B base sc c0 hsc u ((n + 1) * B) (Nat.le_mul_of_pos_left B (by omega)) ::
      markFrom b B base sc c0 hB hsc (u + 1) n
def tagW (b B base u n : ℕ) (l : List Bool) (mem : ℕ → Word w) : ℕ → Word w := fun x =>
  if base + u ≤ x ∧ x < base + u + n then
    ⟨pk b B (fun i => tg b (ent b (mem x).val i) (l.getD ((x - base - u) * B + i) false)) % 2 ^ w,
      Nat.mod_lt _ (Nat.two_pow_pos w)⟩
  else mem x
theorem tagW_step (b B base sc c0 : ℕ) (hsc : ∀ u, sc ≠ base + u) (u n : ℕ)
    (mem : ℕ → Word w) (c : ℕ) (hc : (if u = 0 then c0 else (mem sc).val) = c)
    (ρ : Fin (((n + 1) * B).descFactorial B)) (l' : List Bool) :
    Function.update (tagW b B base (u + 1) n l'
      (fun x => if x = sc ∨ x = base + u then mkG b B base sc u ((n + 1) * B) c0 mem ρ x else mem x))
      sc (Word.zero w) =
    Function.update (tagW b B base u (n + 1) ((pat ((n + 1) * B) B c ρ.val).1 ++ l') mem) sc
      (Word.zero w) := by
  funext x
  by_cases hx : x = sc
  · subst hx; simp
  rw [Function.update_of_ne hx, Function.update_of_ne hx]
  have hlen := pat_len B ((n + 1) * B) c ρ.val
  unfold tagW
  beta_reduce
  by_cases hxu : x = base + u
  · subst hxu
    rw [if_neg (show ¬(base + (u + 1) ≤ base + u ∧ base + u < base + (u + 1) + n) by omega),
      if_pos (show base + u ≤ base + u ∧ base + u < base + u + (n + 1) by omega),
      if_pos (Or.inr rfl)]
    unfold mkG; rw [if_neg hx]
    apply Fin.ext; simp only [Fin.val_mk]; rw [hc]
    congr 1
    apply pk_congr; intro i hi
    congr 1
    rw [show base + u - base - u = 0 by omega, zero_mul, zero_add, List.getD_append _ _ _ _ (by omega)]
  · have hn2 : ¬(x = sc ∨ x = base + u) := by tauto
    by_cases hreg : base + (u + 1) ≤ x ∧ x < base + (u + 1) + n
    · rw [if_pos hreg, if_pos (show base + u ≤ x ∧ x < base + u + (n + 1) by omega)]
      apply Fin.ext; simp only [Fin.val_mk]; rw [if_neg hn2]
      congr 1
      apply pk_congr; intro i hi
      congr 1
      rw [List.getD_append_right _ _ _ _ (by
        rw [hlen]; have h1 : 1 ≤ x - base - u := by omega
        have := Nat.mul_le_mul_right B h1; omega)]
      congr 1
      rw [hlen]
      have : x - base - u = (x - base - (u + 1)) + 1 := by omega
      rw [this, Nat.add_mul, one_mul]; omega
    · rw [if_neg hreg, if_neg (show ¬(base + u ≤ x ∧ x < base + u + (n + 1)) by omega), if_neg hn2]
theorem uF_eq (m : ℕ) [Nonempty (Fin m)] {α : Type} (F : ℕ → PMF α) :
    (PMF.uniformOfFintype (Fin m)).bind (fun ρ => F ρ.val) = (uN m).bind F := by
  rw [uN_eq, PMF.bind_map]; rfl
theorem mark_law (b B base sc c0 : ℕ) (hB : 0 < B) (hsc : ∀ u, sc ≠ base + u) (hc0 : c0 < 2 ^ w) :
    ∀ (n u : ℕ) (mem : ℕ → Word w) (c : ℕ), c ≤ c0 → (u = 0 → c = c0) → (u ≠ 0 → (mem sc).val = c) →
    (PerfORAM.RunD (markFrom b B base sc c0 hB hsc u n) mem).map
      (fun m => Function.update m sc (Word.zero w)) =
    (seqSub (n * B) c).map (fun l => Function.update (tagW b B base u n l mem) sc (Word.zero w))
  | 0, u, mem, c, _, _, _ => by
    simp only [markFrom, zero_mul, seqSub]
    unfold PerfORAM.RunD
    rw [PMF.map_comp, PMF.pure_map]
    have : (Function.comp (fun m => Function.update m sc (Word.zero w))
        fun t => Circuit.run ([] : Circuit (Word w)) t mem) =
        fun _ => Function.update mem sc (Word.zero w) := rfl
    rw [this, show (fun _ : Circuit.Tape ([] : Circuit (Word w)) => Function.update mem sc (Word.zero w))
      = Function.const _ (Function.update mem sc (Word.zero w)) from rfl, PMF.map_const]
    congr 2; funext x; unfold tagW; rw [if_neg (by omega)]
  | n + 1, u, mem, c, hcc, h0, h1 => by
    have hc : (if u = 0 then c0 else (mem sc).val) = c := by
      split_ifs with h
      · exact (h0 h).symm
      · exact h1 h
    simp only [markFrom]
    rw [RunD_cons, PMF.map_bind]
    have hle : B ≤ (n + 1) * B := Nat.le_mul_of_pos_left B (by omega)
    have hstep : ∀ ρ : Fin (((n + 1) * B).descFactorial B),
        (PerfORAM.RunD (markFrom b B base sc c0 hB hsc (u + 1) n)
          ((mkGate b B base sc c0 hsc u ((n + 1) * B) hle).apply mem ρ)).map
            (fun m => Function.update m sc (Word.zero w)) =
        (seqSub (n * B) (pat ((n + 1) * B) B c ρ.val).2).map (fun l' =>
          Function.update (tagW b B base u (n + 1) ((pat ((n + 1) * B) B c ρ.val).1 ++ l') mem) sc
            (Word.zero w)) := by
      intro ρ
      rw [apply_mk b B base sc c0 hsc u _ hle mem ρ]
      have hle' := pat_snd_le B ((n + 1) * B) c ρ.val
      have hc' : (pat ((n + 1) * B) B c ρ.val).2 ≤ c0 := le_trans hle' hcc
      rw [mark_law b B base sc c0 hB hsc hc0 n (u + 1) _ _ hc' (fun h => absurd h (Nat.succ_ne_zero u)) (fun _ => by
        show (if sc = sc ∨ sc = base + u then mkG b B base sc u ((n + 1) * B) c0 mem ρ sc
          else mem sc).val = _
        rw [if_pos (Or.inl rfl)]; unfold mkG; rw [if_pos rfl]; simp only [hc]
        exact Nat.mod_eq_of_lt (by omega))]
      congr 1; funext l'
      exact tagW_step b B base sc c0 hsc u n mem c hc ρ l'
    refine (congrArg (PMF.bind _) (funext hstep)).trans ?_
    have : Nonempty (Fin (((n + 1) * B).descFactorial B)) := ⟨⟨0, Nat.descFactorial_pos.2 hle⟩⟩
    refine Eq.trans (uF_eq (((n + 1) * B).descFactorial B) (fun ρ => (seqSub (n * B) (pat ((n + 1) * B) B c ρ).2).map
      (fun l' => Function.update (tagW b B base u (n + 1) ((pat ((n + 1) * B) B c ρ).1 ++ l') mem) sc
        (Word.zero w)))) ?_
    rw [← pat_law B ((n + 1) * B) c hle, PMF.map_bind]
    congr 1; funext ρ
    rw [PMF.map_comp, show (n + 1) * B - B = n * B by rw [Nat.add_mul, one_mul, Nat.add_sub_cancel]]
    rfl
end SmallX.PORP
end
section
set_option autoImplicit false
namespace SmallX.PORP
open OblivCircuit OptCompactLib SmallX.Pack SmallX.PSort OblivRAMLib2.SecXComb
variable {w : ℕ}
local instance instFlatX5 : Inhabited (Word w) := ⟨⟨0, Nat.two_pow_pos w⟩⟩
theorem bind_pure' {α β : Type} (p : PMF α) (f : α → β) :
    p.bind (fun a => PMF.pure (f a)) = p.map f := PMF.bind_pure_comp f p
noncomputable def zeroC (sc : ℕ) : Circuit (Word w) :=
  opC [sc] (List.nodup_singleton sc) (fun _ _ => Word.zero w)
theorem RunD_zeroC (sc : ℕ) (mem : ℕ → Word w) :
    PerfORAM.RunD (zeroC sc) mem = PMF.pure (Function.update mem sc (Word.zero w)) := by
  apply PerfORAM.RunD_det
  intro t
  unfold zeroC at t ⊢
  rw [run_eq_runD _ (det_opC _ _ _), runD_opC]
  funext x
  by_cases hx : x = sc
  · subst hx; simp
  · rw [Function.update_of_ne hx]; simp [hx]
noncomputable def markC (b B base sc c0 W : ℕ) (hB : 0 < B) (hsc : ∀ u, sc ≠ base + u) :
    Circuit (Word w) :=
  markFrom b B base sc c0 hB hsc 0 W ++ zeroC sc
theorem low_mod (b y : ℕ) : low b (y % 2 ^ b) = low b y := by
  unfold low; exact Nat.mod_mod_of_dvd _ (pow_dvd_pow 2 (Nat.sub_le b 1))
theorem tg_mod (b y : ℕ) (a : Bool) : tg b (y % 2 ^ b) a = tg b y a := by
  unfold tg; rw [low_mod]
theorem low_tg (b y : ℕ) (a : Bool) : low b (tg b y a) = low b y := by
  unfold tg low
  cases a <;> simp only [Bool.false_eq_true, ↓reduceIte, add_zero, Nat.add_mod_right, Nat.mod_mod]
theorem tg_lt (b y : ℕ) (hb : 1 ≤ b) (a : Bool) : tg b y a < 2 ^ b := by
  unfold tg low
  have h1 : y % 2 ^ (b - 1) < 2 ^ (b - 1) := Nat.mod_lt _ (Nat.two_pow_pos _)
  have h2 : 2 ^ b = 2 ^ (b - 1) + 2 ^ (b - 1) := by
    rw [← two_mul, ← pow_succ']; congr 1; omega
  cases a <;> simp <;> omega
theorem tg_true (b y : ℕ) (a : Bool) : tg b y a < 2 ^ (b - 1) ↔ a = true := by
  unfold tg low
  have h1 : y % 2 ^ (b - 1) < 2 ^ (b - 1) := Nat.mod_lt _ (Nat.two_pow_pos _)
  cases a <;> simp <;> omega
theorem region_iff (B base N W x : ℕ) (hB : 0 < B) (hN : N = W * B) :
    (base ≤ x ∧ (x - base) * B < N) ↔ (base + 0 ≤ x ∧ x < base + 0 + W) := by
  subst hN
  constructor
  · rintro ⟨h1, h2⟩; refine ⟨by omega, ?_⟩
    have := (Nat.mul_lt_mul_right hB).1 h2; omega
  · rintro ⟨h1, h2⟩; refine ⟨by omega, ?_⟩
    exact (Nat.mul_lt_mul_right hB).2 (by omega)
theorem mark_wr (b B base sc c0 W N : ℕ) (hB : 0 < B) (hbw : b * B ≤ w) (hsc : ∀ u, sc ≠ base + u)
    (hc0 : c0 < 2 ^ w) (hN : N = W * B) (v : Fin N → ℕ) (mem : ℕ → Word w)
    (hz : mem sc = Word.zero w) :
    PerfORAM.RunD (markC b B base sc c0 W hB hsc) (wrF b B base N v mem) =
      (seqSub N c0).map (fun l => wrF b B base N (fun e => tg b (v e) (toF N l e)) mem) := by
  unfold markC
  rw [PerfORAM.RunD_append, show PerfORAM.RunD (zeroC (w := w) sc) =
    fun m => PMF.pure (Function.update m sc (Word.zero w)) from funext (RunD_zeroC sc)]
  rw [bind_pure', mark_law b B base sc c0 hB hsc hc0 W 0 _ c0 le_rfl (fun _ => rfl)
    (fun h => absurd rfl h), ← hN]
  congr 1; funext l; funext x
  have hscr : ¬ (base ≤ sc ∧ (sc - base) * B < N) := by
    rintro ⟨h1, _⟩; exact hsc (sc - base) (by omega)
  by_cases hx : x = sc
  · subst hx; rw [Function.update_self, wrF_out _ _ _ _ _ _ _ hscr, hz]
  rw [Function.update_of_ne hx]
  unfold tagW
  by_cases hreg : base ≤ x ∧ (x - base) * B < N
  · have hreg' := (region_iff B base N W x hB hN).1 hreg
    rw [if_pos hreg']
    conv_rhs => unfold wrF
    rw [if_pos hreg]
    apply Fin.ext; simp only
    congr 1
    apply pk_congr; intro i hi
    have hlt : (x - base) * B + i < N := by
      rw [hN]; have := (Nat.mul_lt_mul_right hB).1 (lt_of_le_of_lt (Nat.le_refl _) (by
        have := hreg.2; rw [hN] at this; exact this)); nlinarith
    rw [dif_pos ⟨hi, hlt⟩]
    unfold wrF; rw [if_pos hreg]; simp only [pk_mod_w b B hbw]
    rw [ent_pk _ _ _ _ hi, dif_pos ⟨hi, hlt⟩, tg_mod]
    rfl
  · rw [if_neg (fun h => hreg ((region_iff B base N W x hB hN).2 h)), wrF_out _ _ _ _ _ _ _ hreg,
      wrF_out _ _ _ _ _ _ _ hreg]
noncomputable def pe (B : ℕ) : Fin B.factorial ≃ Equiv.Perm (Fin B) :=
  (Fintype.equivFinOfCardEq (by rw [Fintype.card_perm, Fintype.card_fin])).symm
noncomputable def baseG (b B base : ℕ) (mem : ℕ → Word w) (ρ : Fin B.factorial) : ℕ → Word w := fun _ =>
  ⟨pk b B (fun r => if h : r < B then low b (ent b (mem base).val (pe B ρ ⟨r, h⟩)) else 0) % 2 ^ w,
    Nat.mod_lt _ (Nat.two_pow_pos w)⟩
noncomputable def baseC (b B base : ℕ) : Circuit (Word w) :=
  [rgate [base] (List.nodup_singleton base) B.factorial (Nat.factorial_pos B) (baseG b B base)]
theorem base_law (b B base : ℕ) (hB : 0 < B) (hbw : b * B ≤ w) (v : Fin B → ℕ) (mem : ℕ → Word w) :
    PerfORAM.RunD (baseC b B base) (wrF b B base B v mem) =
      (PMF.uniformOfFintype (Equiv.Perm (Fin B))).map
        (fun π => wrF b B base B (fun e => low b (v (π e))) mem) := by
  have : Nonempty (Fin B.factorial) := ⟨⟨0, Nat.factorial_pos B⟩⟩
  unfold baseC
  rw [RunD_cons]
  have e1 : ∀ m : ℕ → Word w, PerfORAM.RunD ([] : Circuit (Word w)) m = PMF.pure m := fun m =>
    PerfORAM.RunD_det _ _ _ (fun _ => rfl)
  simp only [e1]
  rw [bind_pure', ← OblivRAMLib.uniform_map_equiv (pe B), PMF.map_comp]
  congr 1
  refine funext (fun (ρ : Fin B.factorial) => ?_)
  rw [Function.comp_apply, apply_rgate]
  funext x
  have hreg : ∀ y, (base ≤ y ∧ (y - base) * B < B) ↔ y = base := by
    intro y; constructor
    · rintro ⟨h1, h2⟩
      have : y - base < 1 := (Nat.mul_lt_mul_right hB).1 (by simpa using h2)
      omega
    · rintro rfl; simp [hB]
  by_cases hx : x = base
  · subst hx
    simp only [List.mem_singleton, if_true]
    unfold wrF; rw [if_pos ((hreg x).2 rfl)]
    unfold baseG
    apply Fin.ext; simp only
    congr 1; apply pk_congr; intro r hr
    simp only [Nat.sub_self, zero_mul, zero_add]
    rw [dif_pos hr, dif_pos ⟨hr, hr⟩]
    unfold restrictL; rw [if_pos (List.mem_singleton_self _)]
    beta_reduce; rw [if_pos ((hreg x).2 rfl)]
    simp only [pk_mod_w b B hbw, Nat.sub_self, zero_mul, zero_add]
    rw [ent_pk _ _ _ _ (pe B ρ ⟨r, hr⟩).2, dif_pos ⟨(pe B ρ ⟨r, hr⟩).2, (pe B ρ ⟨r, hr⟩).2⟩, low_mod]
  · simp only [List.mem_singleton, hx, if_false]
    rw [wrF_out _ _ _ _ _ _ _ (fun h => hx ((hreg x).1 h)),
      wrF_out _ _ _ _ _ _ _ (fun h => hx ((hreg x).1 h))]
theorem region_W (B base W x : ℕ) (hB : 0 < B) :
    (base ≤ x ∧ (x - base) * B < W * B) ↔ (base ≤ x ∧ x < base + W) := by
  have := region_iff B base (W * B) W x hB rfl; simpa using this
theorem wrF_split (b B base W n N : ℕ) (hB : 0 < B) (hn : n = W * B) (hN : N = n + n)
    (z : Fin N → ℕ) (mem : ℕ → Word w) :
    wrF b B base N z mem = wrF b B base n (fun i => z ⟨i.val, by omega⟩)
      (wrF b B (base + W) n (fun i => z ⟨n + i.val, by omega⟩) mem) := by
  subst hN hn
  funext x
  have hr1 : ∀ a r, a < W → r < B → a * B + r < W * B := fun a r ha hr => by
    have : (a + 1) * B ≤ W * B := Nat.mul_le_mul_right B ha
    rw [Nat.add_mul, one_mul] at this; omega
  by_cases h1 : base ≤ x ∧ x < base + W
  · have hA : base ≤ x ∧ (x - base) * B < W * B + W * B := by
      have := hr1 (x - base) 0 (by omega) hB; omega
    have hB' : base ≤ x ∧ (x - base) * B < W * B := (region_W B base W x hB).2 h1
    unfold wrF; rw [if_pos hA, if_pos hB']
    apply Fin.ext; simp only
    congr 1; apply pk_congr; intro r hr
    have := hr1 (x - base) r (by omega) hr
    rw [dif_pos ⟨hr, by omega⟩, dif_pos ⟨hr, this⟩]
  · rw [wrF_out _ _ _ _ _ _ _ (fun h => h1 ((region_W B base W x hB).1 h))]
    by_cases h2 : base + W ≤ x ∧ x < base + W + W
    · have hA : base ≤ x ∧ (x - base) * B < W * B + W * B := by
        have : (x - base) * B < (W + W) * B := (Nat.mul_lt_mul_right hB).2 (by omega)
        rw [Nat.add_mul] at this; exact ⟨by omega, this⟩
      have hB' : base + W ≤ x ∧ (x - (base + W)) * B < W * B := (region_W B (base + W) W x hB).2 h2
      unfold wrF; rw [if_pos hA, if_pos hB']
      apply Fin.ext; simp only
      congr 1; apply pk_congr; intro r hr
      have := hr1 (x - (base + W)) r (by omega) hr
      have e : (x - base) * B = W * B + (x - (base + W)) * B := by
        rw [← Nat.add_mul]; congr 1; omega
      rw [dif_pos ⟨hr, by omega⟩, dif_pos ⟨hr, this⟩]
      congr 2; omega
    · rw [wrF_out _ _ _ _ _ _ _ (fun h => h2 ((region_W B (base + W) W x hB).1 h)),
        wrF_out _ _ _ _ _ _ _ (fun h => by
          have := (region_W B base (W + W) x hB).1 (by rw [Nat.add_mul]; exact h); omega)]
theorem wrF_comm (b B base W n : ℕ) (hB : 0 < B) (hn : n = W * B) (a c : Fin n → ℕ)
    (mem : ℕ → Word w) :
    wrF b B base n a (wrF b B (base + W) n c mem) = wrF b B (base + W) n c (wrF b B base n a mem) := by
  subst hn
  funext x
  by_cases h1 : base ≤ x ∧ x < base + W
  · have h2 : ¬ (base + W ≤ x ∧ x < base + W + W) := by omega
    rw [wrF_out _ _ (base + W) _ _ _ x (fun h => h2 ((region_W B (base + W) W x hB).1 h))]
    unfold wrF; rw [if_pos ((region_W B base W x hB).2 h1), if_pos ((region_W B base W x hB).2 h1)]
  · have hn1 := fun h => h1 ((region_W B base W x hB).1 h)
    rw [wrF_out _ _ base _ _ _ x hn1]
    by_cases h2 : base + W ≤ x ∧ (x - (base + W)) * B < W * B
    · unfold wrF; rw [if_pos h2, if_pos h2]
    · rw [wrF_out _ _ _ _ _ _ x h2, wrF_out _ _ _ _ _ _ x h2, wrF_out _ _ base _ _ _ x hn1]
theorem cntT_comp {n : ℕ} (A : Fin n → Bool) (σ : Equiv.Perm (Fin n)) :
    PerfORAM.MP.cntT (A ∘ σ) = PerfORAM.MP.cntT A := by
  unfold PerfORAM.MP.cntT
  apply Finset.card_bij (fun j _ => σ j)
  · intro j hj; simpa using hj
  · intro a _ b _ h; exact σ.injective h
  · intro j hj; refine ⟨σ.symm j, by simpa using hj, by simp⟩
noncomputable def sσ (K : ℕ) (y : Fin (2 ^ K) → ℕ) : Equiv.Perm (Fin (2 ^ K)) :=
  Classical.choose (cfold_perm (bitonicSort K).comparators y)
theorem sσ_spec (K : ℕ) (y : Fin (2 ^ K) → ℕ) : (bitonicSort K).exec y = y ∘ sσ K y :=
  Classical.choose_spec (cfold_perm (bitonicSort K).comparators y)
theorem hsc_shift {sc base : ℕ} (hsc : ∀ u, sc ≠ base + u) (d : ℕ) : ∀ u, sc ≠ base + d + u :=
  fun u => by rw [add_assoc]; exact hsc _
noncomputable def porpC (b β sc : ℕ) : (k base : ℕ) → (∀ u, sc ≠ base + u) → Circuit (Word w)
  | 0, base, _ => baseC b (2 ^ β) base
  | k + 1, base, hsc => if k + 1 ≤ β then baseC b (2 ^ β) base else
      markC b (2 ^ β) base sc (2 ^ k) (2 ^ (k + 1 - β)) (Nat.two_pow_pos β) hsc ++
      psortC b β (k + 1) base ++ porpC b β sc k base hsc ++
      porpC b β sc k (base + 2 ^ (k - β)) (hsc_shift hsc _)
theorem pow_split (β k : ℕ) (h : β ≤ k) : 2 ^ k = 2 ^ (k - β) * 2 ^ β := by
  rw [← pow_add]; congr 1; omega
theorem porp_law (b β sc : ℕ) (hb : 1 ≤ b) (hbw : b * 2 ^ β ≤ w) : ∀ (k : ℕ), β ≤ k → k < w →
    ∀ (base : ℕ) (hsc : ∀ u, sc ≠ base + u) (v : Fin (2 ^ k) → ℕ) (mem : ℕ → Word w),
    mem sc = Word.zero w →
    PerfORAM.RunD (porpC b β sc k base hsc) (wrF b (2 ^ β) base (2 ^ k) v mem) =
      (PMF.uniformOfFintype (Equiv.Perm (Fin (2 ^ k)))).map
        (fun π => wrF b (2 ^ β) base (2 ^ k) (fun e => low b (v (π e))) mem)
  | 0, hβ, _, base, hsc, v, mem, _ => by
    obtain rfl : β = 0 := by omega
    exact base_law b 1 base one_pos (by simpa using hbw) v mem
  | k + 1, hβ, hkw, base, hsc, v, mem, hz => by
    by_cases hk : k + 1 ≤ β
    · obtain rfl : β = k + 1 := by omega
      simp only [porpC, if_pos hk]
      exact base_law b _ base (Nat.two_pow_pos _) hbw v mem
    simp only [porpC, if_neg hk]
    set B := 2 ^ β with hBdef
    have hB : 0 < B := Nat.two_pow_pos β
    set W := 2 ^ (k - β) with hW
    set n := 2 ^ k with hndef
    have hn : n = W * B := pow_split β k (by omega)
    have hN : 2 ^ (k + 1) = n + n := by rw [pow_succ]; omega
    have hN' : 2 ^ (k + 1) = 2 ^ (k + 1 - β) * B := pow_split β (k + 1) (by omega)
    rw [PerfORAM.RunD_append, PerfORAM.RunD_append, PerfORAM.RunD_append, PMF.bind_bind,
      PMF.bind_bind]
    rw [mark_wr b B base sc n _ _ hB hbw hsc (Nat.pow_lt_pow_right (by norm_num) (by omega)) hN' v mem hz]
    have hscW : ∀ d M (z : Fin n → ℕ), (∀ u, sc ≠ base + d + u) → M sc = Word.zero w →
        wrF b B (base + d) n z M sc = Word.zero w := by
      intro d M z h hM
      rw [wrF_out _ _ _ _ _ _ _ (fun hr => h (sc - (base + d)) (by omega))]; exact hM
    have hscW0 : ∀ M (z : Fin n → ℕ), M sc = Word.zero w → wrF b B base n z M sc = Word.zero w := by
      intro M z hM
      rw [wrF_out _ _ _ _ _ _ _ (fun hr => hsc (sc - base) (by omega))]; exact hM
    set F : Equiv.Perm (Fin (2 ^ (k + 1))) → (ℕ → Word w) :=
      fun π => wrF b B base (2 ^ (k + 1)) (fun e => low b (v (π e))) mem with hF
    set σA : (Fin (2 ^ (k + 1)) → Bool) → Equiv.Perm (Fin (2 ^ (k + 1))) :=
      fun A => sσ (k + 1) (fun e => tg b (v e) (A e)) with hσA
    have hA : ∀ A : Fin (2 ^ (k + 1)) → Bool,
        (PerfORAM.RunD (psortC b β (k + 1) base)
          (wrF b B base (2 ^ (k + 1)) (fun e => tg b (v e) (A e)) mem)).bind (fun m2 =>
            (PerfORAM.RunD (porpC b β sc k base hsc) m2).bind
              (PerfORAM.RunD (porpC b β sc k (base + 2 ^ (k - β)) (hsc_shift hsc _)))) =
        (PMF.uniformOfFintype (Equiv.Perm (Fin n))).bind (fun π₁ =>
          (PMF.uniformOfFintype (Equiv.Perm (Fin n))).map (fun π₂ => F (σA A * bpC hN.symm π₁ π₂))) := by
      intro A
      set y : Fin (2 ^ (k + 1)) → ℕ := fun e => tg b (v e) (A e) with hy
      have hyl : ∀ e, y e < 2 ^ b := fun e => tg_lt b _ hb _
      rw [PerfORAM.RunD_det _ _ (wrF b B base (2 ^ (k + 1)) ((bitonicSort (k + 1)).exec y) mem)
        (fun t => by rw [run_eq_runD _ (psort_det _ _ _ _), wr_psort b β (k + 1) base hbw y hyl mem]),
        PMF.pure_bind, sσ_spec, wrF_split b B base W n _ hB hn hN]
      rw [porp_law b β sc hb hbw k (by omega) (by omega) base hsc _ _ (hscW W mem _ (hsc_shift hsc W) hz),
        PMF.bind_map]
      congr 1; funext π₁
      simp only [Function.comp_apply]
      rw [wrF_comm b B base W n hB hn,
        porp_law b β sc hb hbw k (by omega) (by omega) (base + W) (hsc_shift hsc W) _ _ (hscW0 mem _ hz)]
      congr 1; funext π₂
      rw [hF]; simp only
      rw [wrF_split b B base W n _ hB hn hN, ← wrF_comm b B base W n hB hn]
      congr 1
      · funext i
        have hi : (⟨i.val, by omega⟩ : Fin (2 ^ (k + 1))).val < n := i.2
        have e1 : bpC hN.symm π₁ π₂ ⟨i.val, by omega⟩ = ⟨(π₁ i).val, by have := (π₁ i).2; omega⟩ :=
          Fin.ext (by rw [bpC_lt hN.symm π₁ π₂ _ hi])
        simp only [Equiv.Perm.coe_mul, Function.comp_apply, e1, hy, low_tg]
        rfl
      · congr 1; funext i
        have hi : n ≤ (⟨n + i.val, by omega⟩ : Fin (2 ^ (k + 1))).val := Nat.le_add_right _ _
        have e1 : bpC hN.symm π₁ π₂ ⟨n + i.val, by omega⟩ = ⟨n + (π₂ i).val, by have := (π₂ i).2; omega⟩ :=
          Fin.ext (by rw [bpC_ge hN.symm π₁ π₂ _ hi]; simp)
        simp only [Equiv.Perm.coe_mul, Function.comp_apply, e1, hy, low_tg]
        rfl
    have hσ : ∀ A : Fin (2 ^ (k + 1)) → Bool, PerfORAM.MP.cntT A = n →
        ∀ i, A (σA A i) = decide (i.val < n) := by
      intro A hA i
      set y : Fin (2 ^ (k + 1)) → ℕ := fun e => tg b (v e) (A e) with hy
      have hmono : Monotone (y ∘ σA A) := by
        rw [hσA]; simp only; rw [← sσ_spec]; exact bitonicSort_sorts (k + 1) ℕ y
      refine PerfORAM.MP.prefix_marks (fun j => A (σA A j)) ?_ ?_ i
      · intro i j hij hj
        have h1 : y (σA A j) < 2 ^ (b - 1) := (tg_true b _ _).2 hj
        have h2 : y (σA A i) ≤ y (σA A j) := hmono hij
        exact (tg_true b _ _).1 (lt_of_le_of_lt h2 h1)
      · exact (cntT_comp A (σA A)).trans hA
    have hbal : (Finset.univ.filter fun A : Fin (2 ^ (k + 1)) → Bool => PerfORAM.MP.cntT A = n).Nonempty :=
      ⟨fun i => decide (i.val < n), by
        simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        unfold PerfORAM.MP.cntT
        simpa using card_lt (2 ^ (k + 1)) n (by omega)⟩
    rw [show (seqSub (2 ^ (k + 1)) n).map (fun l => wrF b B base (2 ^ (k + 1))
        (fun e => tg b (v e) (toF (2 ^ (k + 1)) l e)) mem) =
        ((seqSub (2 ^ (k + 1)) n).map (toF (2 ^ (k + 1)))).map
          (fun A => wrF b B base (2 ^ (k + 1)) (fun e => tg b (v e) (A e)) mem) by
      rw [PMF.map_comp]; rfl]
    rw [seqSub_fun _ n (by omega) hbal, PMF.bind_map]
    refine (congrArg (PMF.bind _) (funext hA)).trans ?_
    rw [← bisect_cast n n _ hN.symm σA hσ hbal, PMF.map_bind]
    congr 1; funext A
    rw [PMF.map_bind]
    congr 1; funext π₁
    rw [PMF.map_comp]; rfl
end SmallX.PORP
end
section
set_option autoImplicit false
namespace SmallX.PORP
open OblivCircuit OptCompactLib SmallX.Pack
variable {w : ℕ}
local instance instFlatX6 : Inhabited (Word w) := ⟨⟨0, Nat.two_pow_pos w⟩⟩
def mapW (b B base u : ℕ) (f : ℕ → ℕ → ℕ) (mem : ℕ → Word w) : Word w :=
  ⟨pk b B (fun r => f (u * B + r) (ent b (mem (base + u)).val r)) % 2 ^ w,
    Nat.mod_lt _ (Nat.two_pow_pos w)⟩
noncomputable def mapC (b B base : ℕ) (f : ℕ → ℕ → ℕ) : ℕ → Circuit (Word w)
  | 0 => []
  | W + 1 => mapC b B base f W ++
      opC [base + W] (List.nodup_singleton _) (fun mem _ => mapW b B base W f mem)
theorem mapC_cost (b B base : ℕ) (f : ℕ → ℕ → ℕ) : ∀ W, Circuit.cost (mapC (w := w) b B base f W) = W
  | 0 => rfl
  | W + 1 => by
    simp only [mapC, cost_append, cost_opC, mapC_cost b B base f W, List.length_singleton]
theorem mapC_det (b B base : ℕ) (f : ℕ → ℕ → ℕ) : ∀ W, Circuit.Deterministic (mapC (w := w) b B base f W)
  | 0 => det_nil
  | W + 1 => det_append (mapC_det b B base f W) (det_opC _ _ _)
theorem mapC_arity (b B base : ℕ) (f : ℕ → ℕ → ℕ) : ∀ W, Circuit.MaxArity (mapC (w := w) b B base f W) 1
  | 0 => arity_nil 1
  | W + 1 => arity_append (mapC_arity b B base f W) (arity_opC _ _ _ (by simp))
theorem mapC_addr (b B base : ℕ) (f : ℕ → ℕ → ℕ) : ∀ W, ∀ g ∈ mapC (w := w) b B base f W, ∀ i,
    ∃ u, u < W ∧ g.addr i = base + u
  | 0, g, hg, _ => by simp [mapC] at hg
  | W + 1, g, hg, i => by
    simp only [mapC, List.mem_append] at hg
    rcases hg with hg | hg
    · obtain ⟨u, hu, he⟩ := mapC_addr b B base f W g hg i
      exact ⟨u, by omega, he⟩
    · simp only [opC, List.mem_singleton] at hg
      subst hg
      exact ⟨W, by omega, List.mem_singleton.1 (List.get_mem _ _)⟩
def mapV {N : ℕ} (B U : ℕ) (f : ℕ → ℕ → ℕ) (v : Fin N → ℕ) : Fin N → ℕ :=
  fun e => if e.val / B < U then f e.val (v e) else v e
theorem map_wr_aux (b B base N W : ℕ) (hB : 0 < B) (hbw : b * B ≤ w) (hN : N = W * B)
    (f : ℕ → ℕ → ℕ) (v : Fin N → ℕ) (hv : ∀ e, v e < 2 ^ b) (mem : ℕ → Word w) :
    ∀ U, U ≤ W → runD (mapC b B base f U) (wrF b B base N v mem) =
      wrF b B base N (mapV B U f v) mem
  | 0, _ => by
    simp only [mapC, runD_nil]
    congr 1
  | U + 1, hU => by
    simp only [mapC]
    rw [runD_append, map_wr_aux b B base N W hB hbw hN f v hv mem U (by omega)]
    rw [runD_opC_of_reads _ _ _ (fun m x hx => by
      simp only [List.mem_singleton] at hx; subst hx
      unfold mapW restrictL; simp)]
    funext x
    have hreg : ∀ y, (base ≤ y ∧ (y - base) * B < N) ↔ (base ≤ y ∧ y < base + W) := by
      intro y; rw [hN]; exact region_W B base W y hB
    by_cases hx : x = base + U
    · subst hx
      simp only [List.mem_singleton, if_true]
      have hr : base ≤ base + U ∧ (base + U - base) * B < N := (hreg _).2 ⟨by omega, by omega⟩
      unfold mapW; apply Fin.ext
      conv_rhs => unfold wrF
      rw [if_pos hr]; simp only
      congr 1; apply pk_congr; intro r hrB
      have hlt : U * B + r < N := by
        rw [hN]; have := Nat.mul_le_mul_right B (show U + 1 ≤ W by omega); rw [Nat.add_mul] at this; omega
      simp only [Nat.add_sub_cancel_left]
      rw [dif_pos ⟨hrB, hlt⟩]
      unfold wrF; rw [if_pos hr]; simp only [pk_mod_w b B hbw, Nat.add_sub_cancel_left]
      rw [ent_pk _ _ _ _ hrB, dif_pos ⟨hrB, hlt⟩]
      unfold mapV
      have hd : (U * B + r) / B = U := by
        rw [Nat.add_comm, Nat.add_mul_div_right _ _ hB, Nat.div_eq_of_lt hrB, zero_add]
      simp only [hd, lt_irrefl, if_false, lt_add_one, if_true, Nat.mod_eq_of_lt (hv _)]
    · simp only [List.mem_singleton, hx, if_false]
      unfold wrF
      split_ifs with h1
      · apply Fin.ext; simp only
        congr 1; apply pk_congr; intro r hrB
        split_ifs with h2
        · unfold mapV
          have hd : ((x - base) * B + r) / B = x - base := by
            rw [Nat.add_comm, Nat.add_mul_div_right _ _ hB, Nat.div_eq_of_lt hrB, zero_add]
          simp only [hd]
          have : x - base ≠ U := fun h => hx (by omega)
          by_cases h3 : x - base < U
          · rw [if_pos h3, if_pos (by omega)]
          · rw [if_neg h3, if_neg (by omega)]
        · rfl
      · rfl
theorem map_wr (b B base N W : ℕ) (hB : 0 < B) (hbw : b * B ≤ w) (hN : N = W * B)
    (f : ℕ → ℕ → ℕ) (v : Fin N → ℕ) (hv : ∀ e, v e < 2 ^ b) (mem : ℕ → Word w) :
    runD (mapC b B base f W) (wrF b B base N v mem) = wrF b B base N (fun e => f e.val (v e)) mem := by
  rw [map_wr_aux b B base N W hB hbw hN f v hv mem W le_rfl]
  congr 1; funext e
  unfold mapV
  rw [if_pos]
  have h1 : e.val < W * B := hN ▸ e.2
  exact (Nat.div_lt_iff_lt_mul hB).2 h1
end SmallX.PORP
end
section
set_option autoImplicit false
namespace SmallX.Scan
open OblivCircuit OptCompactLib
variable {w : ℕ}
local instance instFlatX7 : Inhabited (Word w) := ⟨⟨0, Nat.two_pow_pos w⟩⟩
def scanSt (f : Word w → Word w → Word w × Word w) (s₀ : Word w) (ws : ℕ → Word w) : ℕ → Word w
  | 0 => s₀
  | u + 1 => (f (scanSt f s₀ ws u) (ws u)).1
def scanG (sc base : ℕ) (f : Word w → Word w → Word w × Word w) (u : ℕ) :
    (ℕ → Word w) → (ℕ → Word w) := fun mem x =>
  if x = sc then (f (mem sc) (mem (base + u))).1 else (f (mem sc) (mem (base + u))).2
theorem scan_nd (sc a : ℕ) (h : sc ≠ a) : [sc, a].Nodup := by simp [h]
noncomputable def scanC (sc base : ℕ) (hsc : ∀ u, sc ≠ base + u)
    (f : Word w → Word w → Word w × Word w) : ℕ → Circuit (Word w)
  | 0 => []
  | W + 1 => scanC sc base hsc f W ++
      opC [sc, base + W] (scan_nd sc _ (hsc W)) (scanG sc base f W)
theorem scan_sem (sc base : ℕ) (hsc : ∀ u, sc ≠ base + u)
    (f : Word w → Word w → Word w × Word w) (mem : ℕ → Word w) : ∀ W : ℕ,
    let mem' := runD (scanC sc base hsc f W) mem
    mem' sc = scanSt f (mem sc) (fun u => mem (base + u)) W ∧
    (∀ u < W, mem' (base + u) =
      (f (scanSt f (mem sc) (fun u => mem (base + u)) u) (mem (base + u))).2) ∧
    (∀ x, x ≠ sc → (∀ u < W, x ≠ base + u) → mem' x = mem x)
  | 0 => ⟨rfl, fun u hu => absurd hu (Nat.not_lt_zero _), fun _ _ _ => rfl⟩
  | W + 1 => by
    intro mem'
    obtain ⟨h1, h2, h3⟩ := scan_sem sc base hsc f mem W
    have hm : mem' = fun x => if x ∈ [sc, base + W] then
        scanG sc base f W (runD (scanC sc base hsc f W) mem) x
        else runD (scanC sc base hsc f W) mem x := by
      show runD (scanC sc base hsc f W ++ opC _ _ _) mem = _
      rw [runD_append, runD_opC_of_reads]
      intro m x hx
      simp only [scanG, restrictL, List.mem_cons, List.not_mem_nil, or_false, true_or, if_true,
        or_true]
    have hW : runD (scanC sc base hsc f W) mem (base + W) = mem (base + W) :=
      h3 _ (hsc W).symm (fun u hu h => by omega)
    refine ⟨?_, ?_, ?_⟩
    · rw [hm]; simp only [List.mem_cons, true_or, if_true, scanG]
      rw [h1, hW]; rfl
    · intro u hu
      rw [hm]
      rcases Nat.lt_succ_iff_lt_or_eq.1 hu with hu | rfl
      · have hne : base + u ≠ sc := (hsc u).symm
        have hne2 : base + u ≠ base + W := by omega
        simp only [List.mem_cons, hne, hne2, List.not_mem_nil, or_false, if_false]
        exact h2 u hu
      · have hne : base + u ≠ sc := (hsc u).symm
        simp only [List.mem_cons, true_or, or_true, if_true, scanG, hne, if_false]
        rw [h1, hW]
    · intro x hx hu
      rw [hm]
      have hne2 : x ≠ base + W := hu W (Nat.lt_succ_self _)
      simp only [List.mem_cons, hx, hne2, List.not_mem_nil, or_false, if_false]
      exact h3 x hx (fun u hu' => hu u (Nat.lt_succ_of_lt hu'))
theorem scan_cost (sc base : ℕ) (hsc : ∀ u, sc ≠ base + u)
    (f : Word w → Word w → Word w × Word w) : ∀ W : ℕ,
    Circuit.cost (scanC sc base hsc f W) = 2 * W
  | 0 => rfl
  | W + 1 => by
    simp only [scanC]; rw [cost_append, scan_cost sc base hsc f W, cost_opC]; simp; ring
theorem scan_det (sc base : ℕ) (hsc : ∀ u, sc ≠ base + u)
    (f : Word w → Word w → Word w × Word w) : ∀ W : ℕ,
    Circuit.Deterministic (scanC sc base hsc f W)
  | 0 => det_nil
  | W + 1 => det_append (scan_det sc base hsc f W) (det_opC _ _ _)
theorem scan_arity (sc base : ℕ) (hsc : ∀ u, sc ≠ base + u)
    (f : Word w → Word w → Word w × Word w) : ∀ W : ℕ,
    Circuit.MaxArity (scanC sc base hsc f W) 2
  | 0 => arity_nil 2
  | W + 1 => arity_append (scan_arity sc base hsc f W) (arity_opC _ _ _ (by simp))
theorem scan_addr (sc base : ℕ) (hsc : ∀ u, sc ≠ base + u)
    (f : Word w → Word w → Word w × Word w) : ∀ (W : ℕ) (g : Gate (Word w)),
    g ∈ scanC sc base hsc f W → ∀ i : Fin g.k, g.addr i = sc ∨ ∃ u < W, g.addr i = base + u
  | 0, g, hg, _ => by simp [scanC] at hg
  | W + 1, g, hg, i => by
    simp only [scanC, List.mem_append] at hg
    rcases hg with hg | hg
    · rcases scan_addr sc base hsc f W g hg i with h | ⟨u, hu, h⟩
      · exact Or.inl h
      · exact Or.inr ⟨u, by omega, h⟩
    · simp only [opC, List.mem_singleton] at hg
      subst hg
      have := List.get_mem [sc, base + W] i
      simp only [List.mem_cons, List.not_mem_nil, or_false] at this
      rcases this with h | h
      · exact Or.inl h
      · exact Or.inr ⟨W, by omega, h⟩
end SmallX.Scan
end
section
set_option autoImplicit false
namespace SmallX.PScan
open OblivCircuit OptCompactLib SmallX.Pack SmallX.PORP SmallX.Scan
variable {w : ℕ}
local instance instFlatX8 : Inhabited (Word w) := ⟨⟨0, Nat.two_pow_pos w⟩⟩
abbrev WStep := ℕ → (ℕ → ℕ) → ℕ × (ℕ → ℕ)
def tr (b B x : ℕ) : ℕ → ℕ := fun r => if r < B then ent b x r else 0
def wf (b B : ℕ) (h : WStep) (s x : Word w) : Word w × Word w :=
  (⟨(h s.val (tr b B x.val)).1 % 2 ^ w, Nat.mod_lt _ (Nat.two_pow_pos w)⟩,
   ⟨pk b B (h s.val (tr b B x.val)).2 % 2 ^ w, Nat.mod_lt _ (Nat.two_pow_pos w)⟩)
theorem wf_fst (b B : ℕ) (h : WStep) (s x : Word w) :
    (wf b B h s x).1.val = (h s.val (tr b B x.val)).1 % 2 ^ w := rfl
theorem wf_snd (b B : ℕ) (h : WStep) (s x : Word w) :
    (wf b B h s x).2 = ⟨pk b B (h s.val (tr b B x.val)).2 % 2 ^ w, Nat.mod_lt _ (Nat.two_pow_pos w)⟩ := rfl
def wd {N : ℕ} (B : ℕ) (v : Fin N → ℕ) (u : ℕ) : ℕ → ℕ :=
  fun r => if hr : r < B ∧ u * B + r < N then v ⟨_, hr.2⟩ else 0
def wSt {N : ℕ} (B : ℕ) (h : WStep) (v : Fin N → ℕ) : ℕ → ℕ
  | 0 => 0
  | u + 1 => (h (wSt B h v u) (wd B v u)).1
def wOut {N : ℕ} (B : ℕ) (h : WStep) (v : Fin N → ℕ) : Fin N → ℕ :=
  fun e => (h (wSt B h v (e.val / B)) (wd B v (e.val / B))).2 (e.val % B)
noncomputable def zC (sc : ℕ) : Circuit (Word w) :=
  opC [sc] (List.nodup_singleton sc) (fun _ _ => Word.zero w)
noncomputable def wscanC (b B sc base : ℕ) (hsc : ∀ u, sc ≠ base + u) (h : WStep) (W : ℕ) :
    Circuit (Word w) :=
  scanC sc base hsc (wf b B h) W ++ zC sc
theorem tr_wrF (b B base N W : ℕ) (hB : 0 < B) (hbw : b * B ≤ w) (hN : N = W * B)
    (v : Fin N → ℕ) (hv : ∀ e, v e < 2 ^ b) (mem : ℕ → Word w) (u : ℕ) (hu : u < W) :
    tr b B (wrF b B base N v mem (base + u)).val = wd B v u := by
  funext r
  have hr : base ≤ base + u ∧ (base + u - base) * B < N := by
    refine ⟨by omega, ?_⟩; rw [Nat.add_sub_cancel_left, hN]
    exact (Nat.mul_lt_mul_right hB).2 hu
  unfold tr wd wrF
  rw [if_pos hr]
  simp only [pk_mod_w b B hbw, Nat.add_sub_cancel_left]
  by_cases hrB : r < B
  · rw [if_pos hrB, ent_pk _ _ _ _ hrB]
    have hlt : u * B + r < N := by
      rw [hN]; have := Nat.mul_le_mul_right B (show u + 1 ≤ W by omega)
      rw [Nat.add_mul] at this; omega
    rw [dif_pos ⟨hrB, hlt⟩]
    exact Nat.mod_eq_of_lt (hv _)
  · rw [if_neg hrB, dif_neg (fun h => hrB h.1)]
theorem wscan_wr (b B sc base N W : ℕ) (hsc : ∀ u, sc ≠ base + u) (h : WStep)
    (hB : 0 < B) (hbw : b * B ≤ w) (hN : N = W * B)
    (v : Fin N → ℕ) (hv : ∀ e, v e < 2 ^ b) (hs : ∀ s f, (h s f).1 < 2 ^ w)
    (ho : ∀ s f r, (h s f).2 r < 2 ^ b) (mem : ℕ → Word w) (hm : mem sc = Word.zero w) :
    runD (wscanC b B sc base hsc h W) (wrF b B base N v mem) = wrF b B base N (wOut B h v) mem := by
  have hreg : ∀ y, (base ≤ y ∧ (y - base) * B < N) ↔ (base ≤ y ∧ y < base + W) := by
    intro y; rw [hN]; exact region_W B base W y hB
  have hscout : ¬ (base ≤ sc ∧ (sc - base) * B < N) := by
    intro h1; exact hsc (sc - base) (by omega)
  have hm1 : (wrF b B base N v mem) sc = Word.zero w := by rw [wrF_out _ _ _ _ _ _ _ hscout]; exact hm
  obtain ⟨_, h2, h3⟩ := scan_sem sc base hsc (wf b B h) (wrF b B base N v mem) W
  have hst : ∀ u, u ≤ W → (scanSt (wf b B h) ((wrF b B base N v mem) sc) (fun u => (wrF b B base N v mem) (base + u)) u).val = wSt B h v u := by
    intro u
    induction u with
    | zero => intro _; rw [hm1]; rfl
    | succ u ih =>
      intro hu
      show ((wf b B h) (scanSt (wf b B h) ((wrF b B base N v mem) sc) (fun u => (wrF b B base N v mem) (base + u)) u) ((wrF b B base N v mem) (base + u))).1.val = _
      rw [wf_fst, ih (by omega), tr_wrF b B base N W hB hbw hN v hv mem u (by omega)]
      exact Nat.mod_eq_of_lt (hs _ _)
  unfold wscanC zC
  rw [runD_append, runD_opC_of_reads _ _ _ (fun m x hx => rfl)]
  funext x
  by_cases hx : x = sc
  · subst hx; simp only [List.mem_singleton, if_true]
    rw [wrF_out _ _ _ _ _ _ _ hscout, hm]
  · simp only [List.mem_singleton, hx, if_false]
    by_cases hxr : base ≤ x ∧ x < base + W
    · obtain ⟨u, rfl⟩ : ∃ u, x = base + u := ⟨x - base, by omega⟩
      have hu : u < W := by omega
      rw [h2 u hu, wf_snd, hst u hu.le, tr_wrF b B base N W hB hbw hN v hv mem u hu]
      apply Fin.ext
      conv_rhs => unfold wrF
      rw [if_pos ((hreg _).2 hxr)]
      simp only [Nat.add_sub_cancel_left]
      congr 1; apply pk_congr; intro r hrB
      have hlt : u * B + r < N := by
        rw [hN]; have := Nat.mul_le_mul_right B (show u + 1 ≤ W by omega)
        rw [Nat.add_mul] at this; omega
      rw [dif_pos ⟨hrB, hlt⟩]
      unfold wOut
      have hd : (u * B + r) / B = u := by
        rw [Nat.add_comm, Nat.add_mul_div_right _ _ hB, Nat.div_eq_of_lt hrB, zero_add]
      have hmd : (u * B + r) % B = r := by
        rw [Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hrB]
      simp only [hd, hmd]
    · rw [h3 x hx (fun u hu he => hxr (by omega))]
      rw [wrF_out _ _ _ _ _ _ _ (fun h => hxr ((hreg x).1 h)),
        wrF_out _ _ _ _ _ _ _ (fun h => hxr ((hreg x).1 h))]
theorem wscan_cost (b B sc base : ℕ) (hsc : ∀ u, sc ≠ base + u) (h : WStep) (W : ℕ) :
    Circuit.cost (wscanC (w := w) b B sc base hsc h W) = 2 * W + 1 := by
  unfold wscanC zC; rw [cost_append, scan_cost, cost_opC]; rfl
theorem wscan_det (b B sc base : ℕ) (hsc : ∀ u, sc ≠ base + u) (h : WStep) (W : ℕ) :
    Circuit.Deterministic (wscanC (w := w) b B sc base hsc h W) :=
  det_append (scan_det _ _ _ _ _) (det_opC _ _ _)
theorem wscan_arity (b B sc base : ℕ) (hsc : ∀ u, sc ≠ base + u) (h : WStep) (W : ℕ) :
    Circuit.MaxArity (wscanC (w := w) b B sc base hsc h W) 2 :=
  arity_append (scan_arity _ _ _ _ _) (arity_opC _ _ _ (by simp))
theorem wscan_addr (b B sc base : ℕ) (hsc : ∀ u, sc ≠ base + u) (h : WStep) (W : ℕ)
    (g : Gate (Word w)) (hg : g ∈ wscanC (w := w) b B sc base hsc h W) (i : Fin g.k) :
    g.addr i = sc ∨ ∃ u < W, g.addr i = base + u := by
  unfold wscanC at hg
  rcases List.mem_append.1 hg with hg | hg
  · exact scan_addr sc base hsc _ W g hg i
  · unfold zC opC at hg; simp only [List.mem_singleton] at hg
    subst hg; left; exact List.mem_singleton.1 (List.get_mem _ _)
def foldE (g : ℕ → ℕ → ℕ × ℕ) (s : ℕ) (f : ℕ → ℕ) : ℕ → ℕ
  | 0 => s
  | r + 1 => (g (foldE g s f r) (f r)).1
theorem foldE_add (g : ℕ → ℕ → ℕ × ℕ) (s : ℕ) (f : ℕ → ℕ) (a : ℕ) : ∀ r,
    foldE g s f (a + r) = foldE g (foldE g s f a) (fun i => f (a + i)) r
  | 0 => rfl
  | r + 1 => by
    show (g (foldE g s f (a + r)) (f (a + r))).1 = _
    rw [foldE_add g s f a r]; rfl
theorem foldE_congr (g : ℕ → ℕ → ℕ × ℕ) (s : ℕ) (f f' : ℕ → ℕ) : ∀ r, (∀ i < r, f i = f' i) →
    foldE g s f r = foldE g s f' r
  | 0, _ => rfl
  | r + 1, hf => by
    show (g (foldE g s f r) (f r)).1 = (g (foldE g s f' r) (f' r)).1
    rw [foldE_congr g s f f' r (fun i hi => hf i (by omega)), hf r (by omega)]
def vx {N : ℕ} (v : Fin N → ℕ) (e : ℕ) : ℕ := if h : e < N then v ⟨e, h⟩ else 0
def eSt {N : ℕ} (g : ℕ → ℕ → ℕ × ℕ) (v : Fin N → ℕ) (e : ℕ) : ℕ := foldE g 0 (vx v) e
def eOut {N : ℕ} (g : ℕ → ℕ → ℕ × ℕ) (v : Fin N → ℕ) : Fin N → ℕ :=
  fun e => (g (eSt g v e.val) (v e)).2
theorem eSt_succ {N : ℕ} (g : ℕ → ℕ → ℕ × ℕ) (v : Fin N → ℕ) (e : Fin N) :
    eSt g v (e.val + 1) = (g (eSt g v e.val) (v e)).1 := by
  show (g (foldE g 0 (vx v) e.val) (vx v e.val)).1 = _
  unfold vx; rw [dif_pos e.2]; rfl
def eStep (g : ℕ → ℕ → ℕ × ℕ) (B : ℕ) : WStep :=
  fun s f => (foldE g s f B, fun r => (g (foldE g s f r) (f r)).2)
theorem wd_vx {N : ℕ} (B : ℕ) (v : Fin N → ℕ) (u r : ℕ) (hr : r < B) : wd B v u r = vx v (u * B + r) := by
  unfold wd vx
  by_cases h : u * B + r < N
  · rw [dif_pos ⟨hr, h⟩, dif_pos h]
  · rw [dif_neg (fun h' => h h'.2), dif_neg h]
theorem wSt_eStep {N : ℕ} (g : ℕ → ℕ → ℕ × ℕ) (B : ℕ) (v : Fin N → ℕ) :
    ∀ u, wSt B (eStep g B) v u = eSt g v (u * B)
  | 0 => by simp [wSt, eSt, foldE]
  | u + 1 => by
    show foldE g (wSt B (eStep g B) v u) (wd B v u) B = _
    rw [wSt_eStep g B v u, foldE_congr g _ _ (fun i => vx v (u * B + i)) B
      (fun i hi => wd_vx B v u i hi)]
    unfold eSt; rw [← foldE_add, Nat.add_mul, one_mul]
theorem wOut_eStep {N : ℕ} (g : ℕ → ℕ → ℕ × ℕ) (B : ℕ) (hB : 0 < B) (v : Fin N → ℕ) :
    wOut B (eStep g B) v = eOut g v := by
  funext e
  unfold wOut eOut
  rw [wSt_eStep]
  unfold eStep
  simp only
  have hr : e.val % B < B := Nat.mod_lt _ hB
  rw [wd_vx B v _ _ hr, Nat.div_add_mod' e.val B]
  have : vx v e.val = v e := by unfold vx; rw [dif_pos e.2]
  rw [this]
  congr 2
  rw [foldE_congr g _ _ (fun i => vx v (e.val / B * B + i)) _ (fun i hi => wd_vx B v _ i (by omega))]
  unfold eSt
  conv_rhs => rw [← Nat.div_add_mod' e.val B]
  rw [foldE_add]
noncomputable def escanC (b B sc base : ℕ) (hsc : ∀ u, sc ≠ base + u) (g : ℕ → ℕ → ℕ × ℕ) (W : ℕ) :
    Circuit (Word w) := wscanC b B sc base hsc (eStep g B) W
theorem escan_wr (b B sc base N W : ℕ) (hsc : ∀ u, sc ≠ base + u) (g : ℕ → ℕ → ℕ × ℕ)
    (hB : 0 < B) (hbw : b * B ≤ w) (hN : N = W * B)
    (v : Fin N → ℕ) (hv : ∀ e, v e < 2 ^ b) (hs : ∀ s x, (g s x).1 < 2 ^ w)
    (ho : ∀ s x, (g s x).2 < 2 ^ b) (mem : ℕ → Word w) (hm : mem sc = Word.zero w) :
    runD (escanC b B sc base hsc g W) (wrF b B base N v mem) = wrF b B base N (eOut g v) mem := by
  unfold escanC
  rw [wscan_wr b B sc base N W hsc _ hB hbw hN v hv ?_ (fun s f r => ho _ _) mem hm,
    wOut_eStep g B hB]
  intro s f
  show foldE g s f B < 2 ^ w
  obtain ⟨B', rfl⟩ : ∃ B', B = B' + 1 := ⟨B - 1, by omega⟩
  exact hs _ _
def lStep (B : ℕ) (F : (ℕ → ℕ) → ℕ → ℕ) : WStep := fun _ f => (0, F f)
def lOut {N : ℕ} (B : ℕ) (F : (ℕ → ℕ) → ℕ → ℕ) (v : Fin N → ℕ) : Fin N → ℕ :=
  fun e => F (wd B v (e.val / B)) (e.val % B)
noncomputable def lmapC (b B sc base : ℕ) (hsc : ∀ u, sc ≠ base + u) (F : (ℕ → ℕ) → ℕ → ℕ) (W : ℕ) :
    Circuit (Word w) := wscanC b B sc base hsc (lStep B F) W
theorem lmap_wr (b B sc base N W : ℕ) (hsc : ∀ u, sc ≠ base + u) (F : (ℕ → ℕ) → ℕ → ℕ)
    (hB : 0 < B) (hbw : b * B ≤ w) (hN : N = W * B)
    (v : Fin N → ℕ) (hv : ∀ e, v e < 2 ^ b) (ho : ∀ f r, F f r < 2 ^ b)
    (mem : ℕ → Word w) (hm : mem sc = Word.zero w) :
    runD (lmapC b B sc base hsc F W) (wrF b B base N v mem) = wrF b B base N (lOut B F v) mem := by
  unfold lmapC
  rw [wscan_wr b B sc base N W hsc _ hB hbw hN v hv (fun _ _ => Nat.two_pow_pos w)
    (fun s f r => ho _ _) mem hm]
  rfl
end SmallX.PScan
end
section
set_option autoImplicit false
namespace SmallX.PGC
open OblivCircuit OptCompactLib SmallX.Pack SmallX.PORP SmallX.PSort SmallX.PScan Finset
variable {w : ℕ}
theorem fin_strictMono_id {N : ℕ} (f : Fin N → Fin N) (hf : StrictMono f) (x : Fin N) : f x = x :=
  le_antisymm hf.apply_le hf.le_apply
theorem sort_spec (K : ℕ) (v : Fin (2 ^ K) → ℕ) (hv : Function.Injective v) :
    ∃ σ : Equiv.Perm (Fin (2 ^ K)), (bitonicSort K).exec v = v ∘ σ ∧
      StrictMono ((bitonicSort K).exec v) := by
  obtain ⟨σ, hσ⟩ := cfold_perm (bitonicSort K).comparators v
  have he : (bitonicSort K).exec v = v ∘ σ := hσ
  refine ⟨σ, he, (bitonicSort_sorts K ℕ v).strictMono_of_injective ?_⟩
  rw [he]; exact hv.comp σ.injective
theorem lex_le (Y a a' l l' : ℕ) (hl : l < Y) (hl' : l' < Y) :
    a * Y + l ≤ a' * Y + l' ↔ a < a' ∨ (a = a' ∧ l ≤ l') := by
  constructor
  · intro h
    rcases lt_trichotomy a a' with h1 | rfl | h1
    · exact Or.inl h1
    · exact Or.inr ⟨rfl, by omega⟩
    · exfalso
      have : (a' + 1) * Y ≤ a * Y := Nat.mul_le_mul_right Y h1
      rw [Nat.add_mul, one_mul] at this; omega
  · rintro (h | ⟨rfl, h⟩)
    · have : (a + 1) * Y ≤ a' * Y := Nat.mul_le_mul_right Y h
      rw [Nat.add_mul, one_mul] at this; omega
    · omega
theorem div_lex (Y a l : ℕ) (hl : l < Y) : (a * Y + l) / Y = a := by
  have hY : 0 < Y := by omega
  rw [Nat.add_comm, Nat.add_mul_div_right _ _ hY, Nat.div_eq_of_lt hl, zero_add]
variable (z : ℕ)
def kenc (k : ℕ) (r : ℕ → ℕ) : ℕ :=
  pk z 8 (fun i => if i = 6 then k % 2 ^ z else if i = 7 then k / 2 ^ z else r i)
theorem pk6_lt (r : ℕ → ℕ) : pk z 6 r < 2 ^ (z * 6) := pk_lt z 6 r
theorem kenc_eq (k : ℕ) (r : ℕ → ℕ) (hk : k < 2 ^ z * 2 ^ z) : kenc z k r = k * 2 ^ (z * 6) + pk z 6 r := by
  unfold kenc
  show pk z 6 _ + (_ % 2 ^ z) * 2 ^ (z * 6) + (_ % 2 ^ z) * 2 ^ (z * 7) = _
  simp only [show (6 : ℕ) = 6 from rfl, if_true, show (7 : ℕ) ≠ 6 by decide, if_false]
  rw [pk_congr z 6 _ r (fun i hi => by rw [if_neg (by omega), if_neg (by omega)])]
  have hq : k / 2 ^ z < 2 ^ z := Nat.div_lt_of_lt_mul hk
  rw [Nat.mod_mod, Nat.mod_eq_of_lt hq]
  have h7 : 2 ^ (z * 7) = 2 ^ z * 2 ^ (z * 6) := by rw [← pow_add]; ring_nf
  rw [h7]
  have := Nat.div_add_mod k (2 ^ z)
  calc pk z 6 r + k % 2 ^ z * 2 ^ (z * 6) + k / 2 ^ z * (2 ^ z * 2 ^ (z * 6))
      = (2 ^ z * (k / 2 ^ z) + k % 2 ^ z) * 2 ^ (z * 6) + pk z 6 r := by ring
    _ = _ := by rw [this]
theorem kenc_lt (k : ℕ) (r : ℕ → ℕ) : kenc z k r < 2 ^ (z * 8) := pk_lt z 8 _
theorem ent_kenc (k : ℕ) (r : ℕ → ℕ) (i : ℕ) (hi : i < 6) : ent z (kenc z k r) i = r i % 2 ^ z := by
  unfold kenc; rw [ent_pk _ _ _ _ (by omega), if_neg (by omega), if_neg (by omega)]
theorem ent_kenc7 (k : ℕ) (r : ℕ → ℕ) (hk : k < 2 ^ z * 2 ^ z) : ent z (kenc z k r) 7 = k / 2 ^ z := by
  unfold kenc; rw [ent_pk _ _ _ _ (by omega), if_neg (by omega), if_pos rfl]
  exact Nat.mod_eq_of_lt (Nat.div_lt_of_lt_mul hk)
theorem kenc_congr (k : ℕ) (r r' : ℕ → ℕ) (h : ∀ i < 6, r i = r' i) : kenc z k r = kenc z k r' := by
  unfold kenc; apply pk_congr; intro i hi
  split_ifs <;> first | rfl | exact h i (by omega)
theorem ent_pk6 (r : ℕ → ℕ) (i : ℕ) (hi : i < 6) : ent z (pk z 6 r) i = r i % 2 ^ z := ent_pk _ _ _ _ hi
theorem pk6_congr (r r' : ℕ → ℕ) (h : ∀ i < 6, r i = r' i) : pk z 6 r = pk z 6 r' := pk_congr z 6 r r' h
def gS (act : (ℕ → ℕ) → Bool) (cf : ℕ) : ℕ → ℕ → ℕ × ℕ := fun s x =>
  let f := ent z x
  let a := if act f then 1 else 0
  let c := if s / 2 ^ z = f 7 + 1 then s % 2 ^ z + a else a
  ((f 7 + 1) * 2 ^ z + c, kenc z (f 0 * 2 ^ z) (Function.update f cf c))
noncomputable def cntG {N : ℕ} (kk : (ℕ → ℕ) → ℕ) (act : (ℕ → ℕ) → Bool) (r : Fin N → ℕ → ℕ)
    (x : Fin N) : ℕ :=
  (univ.filter fun y => kk (r y) / 2 ^ z = kk (r x) / 2 ^ z ∧ kk (r y) ≤ kk (r x) ∧ act (r y) = true).card
noncomputable def gcC (β K base sc : ℕ) (hsc : ∀ u, sc ≠ base + u) (kk : (ℕ → ℕ) → ℕ)
    (act : (ℕ → ℕ) → Bool) (cf : ℕ) : Circuit (Word w) :=
  mapC (z * 8) (2 ^ β) base (fun _ x => kenc z (kk (ent z x)) (ent z x)) (2 ^ (K - β)) ++
  psortC (z * 8) β K base ++
  escanC (z * 8) (2 ^ β) sc base hsc (gS z act cf) (2 ^ (K - β)) ++
  psortC (z * 8) β K base ++
  mapC (z * 8) (2 ^ β) base (fun _ x => pk z 6 (ent z x)) (2 ^ (K - β))
theorem card_succ {N : ℕ} (Q : Fin N → Prop) [DecidablePred Q] (p : ℕ) (hp : p + 1 < N) :
    (univ.filter fun p' : Fin N => p'.val ≤ p + 1 ∧ Q p').card =
      (univ.filter fun p' : Fin N => p'.val ≤ p ∧ Q p').card + if Q ⟨p + 1, hp⟩ then 1 else 0 := by
  rw [card_filter, card_filter]
  have : ∀ p' : Fin N, (if p'.val ≤ p + 1 ∧ Q p' then 1 else 0) =
      (if p'.val ≤ p ∧ Q p' then 1 else 0) + (if p' = ⟨p + 1, hp⟩ then (if Q p' then 1 else 0) else 0) := by
    intro p'
    by_cases h : p' = ⟨p + 1, hp⟩
    · subst h; simp
    · have : p'.val ≠ p + 1 := fun e => h (Fin.ext e)
      rw [if_neg h, add_zero]
      by_cases hq : Q p' <;> simp only [hq, and_true, and_false] <;> split_ifs <;> omega
  rw [sum_congr rfl (fun p' _ => this p'), sum_add_distrib, sum_ite_eq']
  simp
theorem card_zero' {N : ℕ} (Q : Fin N → Prop) [DecidablePred Q] (hp : 0 < N) :
    (univ.filter fun p' : Fin N => p'.val ≤ 0 ∧ Q p').card = if Q ⟨0, hp⟩ then 1 else 0 := by
  rw [card_filter]
  have : ∀ p' : Fin N, (if p'.val ≤ 0 ∧ Q p' then 1 else 0) =
      (if p' = ⟨0, hp⟩ then (if Q p' then 1 else 0) else 0) := by
    intro p'
    by_cases h : p' = ⟨0, hp⟩
    · subst h; simp
    · have : p'.val ≠ 0 := fun e => h (Fin.ext e)
      rw [if_neg h]; split_ifs <;> omega
  rw [sum_congr rfl (fun p' _ => this p'), sum_ite_eq']
  simp
theorem gS_fst (act : (ℕ → ℕ) → Bool) (cf s x : ℕ) :
    (gS z act cf s x).1 = (ent z x 7 + 1) * 2 ^ z +
      (if s / 2 ^ z = ent z x 7 + 1 then s % 2 ^ z + (if act (ent z x) then 1 else 0)
        else (if act (ent z x) then 1 else 0)) := rfl
theorem gc_wr (β K base sc : ℕ) (hsc : ∀ u, sc ≠ base + u) (kk : (ℕ → ℕ) → ℕ)
    (act : (ℕ → ℕ) → Bool) (cf : ℕ) (hcf1 : 1 ≤ cf) (hcf : cf < 6) (hβK : β ≤ K)
    (hbw : z * 8 * 2 ^ β ≤ w) (hKz : 2 ^ K < 2 ^ z)
    (r : Fin (2 ^ K) → ℕ → ℕ) (hr0 : ∀ x, r x 0 = x.val) (hrZ : ∀ x i, r x i < 2 ^ z)
    (hkk : ∀ f f', (∀ i < 6, f i = f' i) → kk f = kk f')
    (hact : ∀ f f', (∀ i < 6, f i = f' i) → act f = act f')
    (hkZ : ∀ x, kk (r x) < 2 ^ z * 2 ^ z) (hki : ∀ x y, kk (r x) = kk (r y) → x = y)
    (mem : ℕ → Word w) (hm : mem sc = Word.zero w) :
    runD (gcC (w := w) z β K base sc hsc kk act cf)
      (wrF (z * 8) (2 ^ β) base (2 ^ K) (fun x => pk z 6 (r x)) mem) =
      wrF (z * 8) (2 ^ β) base (2 ^ K)
        (fun x => pk z 6 (Function.update (r x) cf (cntG z kk act r x))) mem := by
  classical
  have hB : 0 < 2 ^ β := Nat.two_pow_pos β
  have hN : (2 ^ K) = 2 ^ (K - β) * 2 ^ β := by rw [← pow_add]; congr 1; omega
  have hbw' : z * 8 * 2 ^ β ≤ w := hbw
  have hZ2 : 2 ≤ (2 ^ z) := by
    have : 0 < z := by
      by_contra h0; have : z = 0 := by omega
      rw [this] at hKz; have := Nat.one_le_two_pow (n := K); simp at hKz
    calc 2 = 2 ^ 1 := rfl
      _ ≤ (2 ^ z) := Nat.pow_le_pow_right (by norm_num) this
  have hlt8 : ∀ t, t < 2 ^ (z * 6) → t < 2 ^ (z * 8) := fun t ht =>
    lt_of_lt_of_le ht (Nat.pow_le_pow_right (by norm_num) (by omega))
  have hdec : ∀ x, ∀ i < 6, ent z (pk z 6 (r x)) i = r x i := fun x i hi => by
    rw [ent_pk6 z _ i hi, Nat.mod_eq_of_lt (hrZ x i)]
  set v1 : Fin (2 ^ K) → ℕ := fun x => kenc z (kk (r x)) (r x) with hv1
  have hv1e : ∀ x, v1 x = kk (r x) * (2 ^ (z * 6)) + pk z 6 (r x) := fun x => kenc_eq z _ _ (hkZ x)
  have hv1d : ∀ x, v1 x / (2 ^ (z * 6)) = kk (r x) := fun x => by rw [hv1e]; exact div_lex (2 ^ (z * 6)) _ _ (pk6_lt z _)
  have hinj1 : Function.Injective v1 := fun x y h => hki x y (by rw [← hv1d x, ← hv1d y, h])
  have s1 : runD (mapC (z * 8) (2 ^ β) base (fun _ x => kenc z (kk (ent z x)) (ent z x)) (2 ^ (K - β)))
      (wrF (z * 8) (2 ^ β) base (2 ^ K) (fun x => pk z 6 (r x)) mem) = wrF (z * 8) (2 ^ β) base (2 ^ K) v1 mem := by
    rw [map_wr _ _ base (2 ^ K) _ hB hbw hN _ _ (fun x => hlt8 _ (pk6_lt z _)) mem]
    congr 1; funext x
    show kenc z (kk (ent z (pk z 6 (r x)))) (ent z (pk z 6 (r x))) = kenc z (kk (r x)) (r x)
    rw [hkk _ (r x) (hdec x)]; exact kenc_congr z _ _ _ (hdec x)
  obtain ⟨σ, hσ, hmono⟩ := sort_spec K v1 hinj1
  set u := (bitonicSort K).exec v1 with hu
  have s2 : runD (psortC (z * 8) β K base) (wrF (z * 8) (2 ^ β) base (2 ^ K) v1 mem) =
      wrF (z * 8) (2 ^ β) base (2 ^ K) u mem :=
    wr_psort (z * 8) β K base hbw v1 (fun x => kenc_lt z _ _) mem
  set ρ : Fin (2 ^ K) → ℕ → ℕ := fun p => r (σ p) with hρ
  have hup : ∀ p, u p = v1 (σ p) := fun p => by rw [hσ]; rfl
  have hent : ∀ p, ∀ i < 6, ent z (u p) i = ρ p i := fun p i hi => by
    rw [hup]; show ent z (kenc z _ _) i = _; rw [ent_kenc z _ _ i hi, Nat.mod_eq_of_lt (hrZ _ i)]
  have hent7 : ∀ p, ent z (u p) 7 = kk (ρ p) / (2 ^ z) := fun p => by
    rw [hup]; exact ent_kenc7 z _ _ (hkZ _)
  have hact' : ∀ p, act (ent z (u p)) = act (ρ p) := fun p => hact _ _ (hent p)
  set grp : Fin (2 ^ K) → ℕ := fun p => kk (ρ p) / (2 ^ z) with hgrp
  have hgm : ∀ p q : Fin (2 ^ K), p ≤ q → grp p ≤ grp q := by
    intro p q hpq
    have h1 : u p ≤ u q := hmono.monotone hpq
    rw [hup, hup] at h1
    have h2 := Nat.div_le_div_right (c := (2 ^ (z * 6))) h1
    rw [hv1d, hv1d] at h2
    exact Nat.div_le_div_right h2
  set cnt : Fin (2 ^ K) → ℕ := fun p =>
    (univ.filter fun p' : Fin (2 ^ K) => p'.val ≤ p.val ∧ (grp p' = grp p ∧ act (ρ p') = true)).card with hcnt
  have hcntN : ∀ p, cnt p < (2 ^ z) := fun p => by
    refine lt_of_le_of_lt ?_ hKz
    exact le_trans (card_le_univ _) (by simp)
  set cv : ℕ → ℕ → ℕ := fun s x => if s / (2 ^ z) = ent z x 7 + 1 then s % (2 ^ z) + (if act (ent z x) then 1 else 0)
      else (if act (ent z x) then 1 else 0) with hcv
  have hC : ∀ (p : ℕ) (hp : p < (2 ^ K)), cv (eSt (gS z act cf) u p) (u ⟨p, hp⟩) = cnt ⟨p, hp⟩ := by
    intro p
    induction p with
    | zero =>
      intro hp
      have h0 : eSt (gS z act cf) u 0 = 0 := rfl
      rw [h0]
      show (if 0 / (2 ^ z) = _ + 1 then _ else _) = _
      rw [Nat.zero_div, if_neg (by omega), hact']
      show _ = (univ.filter fun p' : Fin (2 ^ K) => p'.val ≤ 0 ∧ (grp p' = grp ⟨0, hp⟩ ∧ act (ρ p') = true)).card
      rw [card_zero' _ hp]
      simp only [true_and]
    | succ p ih =>
      intro hp
      have ih' := ih (by omega)
      have hs : eSt (gS z act cf) u (p + 1) = (grp ⟨p, by omega⟩ + 1) * (2 ^ z) + cnt ⟨p, by omega⟩ := by
        have e1 : eSt (gS z act cf) u (p + 1) =
            (gS z act cf (eSt (gS z act cf) u p) (u ⟨p, by omega⟩)).1 := eSt_succ _ u ⟨p, by omega⟩
        have e2 : (gS z act cf (eSt (gS z act cf) u p) (u ⟨p, by omega⟩)).1 =
            (ent z (u ⟨p, by omega⟩) 7 + 1) * 2 ^ z + cv (eSt (gS z act cf) u p) (u ⟨p, by omega⟩) := rfl
        rw [e1, e2, ih', hent7]
      rw [hs]
      have hq : ((grp ⟨p, by omega⟩ + 1) * (2 ^ z) + cnt ⟨p, by omega⟩) / (2 ^ z) = grp ⟨p, by omega⟩ + 1 :=
        div_lex (2 ^ z) _ _ (hcntN _)
      have hr' : ((grp ⟨p, by omega⟩ + 1) * (2 ^ z) + cnt ⟨p, by omega⟩) % (2 ^ z) = cnt ⟨p, by omega⟩ := by
        rw [Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt (hcntN _)]
      show (if _ / (2 ^ z) = _ + 1 then _ % (2 ^ z) + _ else _) = _
      rw [hq, hr', hent7, hact']
      show _ = (univ.filter fun p' : Fin (2 ^ K) => p'.val ≤ p + 1 ∧
        (grp p' = grp ⟨p + 1, hp⟩ ∧ act (ρ p') = true)).card
      rw [card_succ _ p hp]
      by_cases hg : grp ⟨p, by omega⟩ = grp ⟨p + 1, hp⟩
      · rw [if_pos (by simp only [hgrp] at hg ⊢; omega)]
        simp only [hcnt, hg, true_and]
      · rw [if_neg (by simp only [hgrp] at hg ⊢; omega)]
        have hlt : grp ⟨p, by omega⟩ < grp ⟨p + 1, hp⟩ :=
          lt_of_le_of_ne (hgm _ _ (by simp [Fin.le_iff_val_le_val])) hg
        have h0 : (univ.filter fun p' : Fin (2 ^ K) => p'.val ≤ p ∧
            (grp p' = grp ⟨p + 1, hp⟩ ∧ act (ρ p') = true)).card = 0 := by
          rw [card_eq_zero, filter_eq_empty_iff]
          rintro p' - ⟨h1, h2, -⟩
          have := hgm p' ⟨p, by omega⟩ (by simp [Fin.le_iff_val_le_val, h1])
          omega
        rw [h0, zero_add]
        simp only [true_and]
  set out : Fin (2 ^ K) → ℕ := eOut (gS z act cf) u with hout
  have hout_eq : ∀ p, out p = kenc z ((σ p).val * (2 ^ z)) (Function.update (ρ p) cf (cnt p)) := by
    intro p
    have e2 : out p = kenc z (ent z (u p) 0 * 2 ^ z) (Function.update (ent z (u p)) cf
        (cv (eSt (gS z act cf) u p.val) (u p))) := rfl
    have h0 : ent z (u p) 0 = (σ p).val := by rw [hent p 0 (by norm_num)]; exact hr0 _
    have hc := hC p.val p.2
    simp only [Fin.eta] at hc
    rw [e2, h0, hc]
    apply kenc_congr; intro i hi
    by_cases hic : i = cf
    · subst hic; simp
    · rw [Function.update_of_ne hic, Function.update_of_ne hic]; exact hent p i hi
  have hkey : ∀ p : Fin (2 ^ K), (σ p).val * (2 ^ z) < (2 ^ z) * (2 ^ z) := fun p =>
    (Nat.mul_lt_mul_right (by omega)).2 (lt_of_lt_of_le (σ p).2 hKz.le)
  have houtd : ∀ p, out p / (2 ^ (z * 6)) / (2 ^ z) = (σ p).val := by
    intro p
    rw [hout_eq, kenc_eq z _ _ (hkey p), div_lex (2 ^ (z * 6)) _ _ (pk6_lt z _)]
    exact Nat.mul_div_cancel _ (by omega)
  have hinj2 : Function.Injective out := fun p q h => σ.injective (Fin.ext (by rw [← houtd p, ← houtd q, h]))
  have s3 : runD (escanC (z * 8) (2 ^ β) sc base hsc (gS z act cf) (2 ^ (K - β)))
      (wrF (z * 8) (2 ^ β) base (2 ^ K) u mem) = wrF (z * 8) (2 ^ β) base (2 ^ K) out mem := by
    refine escan_wr (z * 8) (2 ^ β) sc base (2 ^ K) (2 ^ (K - β)) hsc _ hB hbw hN u
      (fun p => by rw [hup]; exact kenc_lt z _ _) ?_ (fun s x => kenc_lt z _ _) mem hm
    intro s x
    rw [gS_fst]
    have h7 : ent z x 7 < (2 ^ z) := ent_lt z x 7
    have hw3 : (2 ^ z) * (2 ^ z) * (2 ^ z) ≤ 2 ^ w := by
      rw [← pow_add, ← pow_add]
      exact Nat.pow_le_pow_right (by norm_num) (by
        have : z * 8 ≤ z * 8 * 2 ^ β := Nat.le_mul_of_pos_right _ hB
        omega)
    have hc : (if s / (2 ^ z) = ent z x 7 + 1 then s % (2 ^ z) + (if act (ent z x) then 1 else 0)
        else (if act (ent z x) then 1 else 0)) ≤ (2 ^ z) := by
      have := Nat.mod_lt s (show 0 < (2 ^ z) by omega)
      split_ifs <;> omega
    have : (ent z x 7 + 1) * (2 ^ z) ≤ (2 ^ z) * (2 ^ z) := Nat.mul_le_mul_right (2 ^ z) (by omega)
    have : (2 ^ z) * (2 ^ z) + (2 ^ z) < (2 ^ z) * (2 ^ z) * (2 ^ z) := by nlinarith
    omega
  obtain ⟨σ2, hσ2, hmono2⟩ := sort_spec K out hinj2
  have hσσ : ∀ x, σ (σ2 x) = x := by
    refine fin_strictMono_id (fun x => σ (σ2 x)) ?_
    intro x y hxy
    have h1 := hmono2 hxy
    rw [hσ2] at h1
    simp only [Function.comp] at h1
    have h2 := Nat.div_le_div_right (c := (2 ^ z)) (Nat.div_le_div_right (c := (2 ^ (z * 6))) h1.le)
    rw [houtd, houtd] at h2
    refine lt_of_le_of_ne (Fin.le_iff_val_le_val.2 h2) ?_
    intro he; rw [σ.injective he] at h1; exact lt_irrefl _ h1
  have s4 : runD (psortC (z * 8) β K base) (wrF (z * 8) (2 ^ β) base (2 ^ K) out mem) =
      wrF (z * 8) (2 ^ β) base (2 ^ K) (out ∘ σ2) mem := by
    rw [← hσ2]; exact wr_psort (z * 8) β K base hbw out (fun p => by rw [hout_eq]; exact kenc_lt z _ _) mem
  have s5 : runD (mapC (z * 8) (2 ^ β) base (fun _ x => pk z 6 (ent z x)) (2 ^ (K - β)))
      (wrF (z * 8) (2 ^ β) base (2 ^ K) (out ∘ σ2) mem) =
      wrF (z * 8) (2 ^ β) base (2 ^ K) (fun x => pk z 6 (Function.update (r x) cf (cnt (σ2 x)))) mem := by
    rw [map_wr _ _ base (2 ^ K) _ hB hbw hN _ _ (fun p => by
      simp only [Function.comp]; rw [hout_eq]; exact kenc_lt z _ _) mem]
    congr 1; funext x
    simp only [Function.comp]
    rw [hout_eq]
    apply pk6_congr; intro i hi
    rw [ent_kenc z _ _ i hi]
    have : ρ (σ2 x) = r x := by simp only [hρ, hσσ]
    rw [this]
    by_cases hic : i = cf
    · subst hic; simp only [Function.update_self]; exact Nat.mod_eq_of_lt (hcntN _)
    · rw [Function.update_of_ne hic]; exact Nat.mod_eq_of_lt (hrZ x i)
  unfold gcC
  rw [runD_append, runD_append, runD_append, runD_append, s1, s2, s3, s4, s5]
  congr 1; funext x
  congr 2
  show (univ.filter fun p' : Fin (2 ^ K) => p'.val ≤ (σ2 x).val ∧
    (grp p' = grp (σ2 x) ∧ act (ρ p') = true)).card = cntG z kk act r x
  unfold cntG
  refine card_nbij' (fun p => σ p) (fun y => σ.symm y) ?_ ?_ ?_ ?_
  · intro p hp
    simp only [coe_filter, mem_univ, true_and, Set.mem_ofPred_eq] at hp ⊢
    obtain ⟨h1, h2, h3⟩ := hp
    have hx : σ (σ2 x) = x := hσσ x
    refine ⟨?_, ?_, h3⟩
    · have := h2; simp only [hgrp, hρ, hx] at this; exact this
    · have hle : u p ≤ u (σ2 x) := hmono.monotone (Fin.le_iff_val_le_val.2 h1)
      rw [hup, hup, hx, hv1e, hv1e] at hle
      rcases (lex_le (2 ^ (z * 6)) _ _ _ _ (pk6_lt z _) (pk6_lt z _)).1 hle with h | ⟨h, -⟩
      · exact h.le
      · exact h.le
  · intro y hy
    simp only [coe_filter, mem_univ, true_and, Set.mem_ofPred_eq] at hy ⊢
    obtain ⟨h1, h2, h3⟩ := hy
    have hx : σ (σ2 x) = x := hσσ x
    refine ⟨?_, ?_, by simpa [hρ] using h3⟩
    · have hle : v1 y ≤ v1 x := by
        rw [hv1e, hv1e]
        rcases lt_or_eq_of_le h2 with h | h
        · exact ((lex_le (2 ^ (z * 6)) _ _ _ _ (pk6_lt z _) (pk6_lt z _)).2 (Or.inl h))
        · rw [hki _ _ h]
      have : u (σ.symm y) ≤ u (σ2 x) := by rw [hup, hup, hx]; simpa using hle
      exact Fin.le_iff_val_le_val.1 (hmono.le_iff_le.1 this)
    · simp only [hgrp, hρ, hx, Equiv.apply_symm_apply]; exact h1
  · intro p _; simp
  · intro y _; simp
end SmallX.PGC
end
section
namespace OblivRAMLib.CkPeel
variable {n : ℕ} (b : Fin n → Fin 2 → ℕ)
def deg (st : Fin n → ℕ) (v : ℕ) : ℕ :=
  (Finset.univ.filter fun p : Fin n × Fin 2 => st p.1 = 1 ∧ b p.1 p.2 = v).card
def step (st : Fin n → ℕ) : Fin n → ℕ := fun i =>
  if st i = 1 then (if deg b st (b i 0) ≤ 3 then 2 else if deg b st (b i 1) ≤ 3 then 3 else 1)
  else st i
def held (st : Fin n → ℕ) (i : Fin n) (v : ℕ) : Prop :=
  (st i = 2 ∧ b i 0 = v) ∨ (st i = 3 ∧ b i 1 = v)
instance instFlatX9 (st : Fin n → ℕ) (i : Fin n) (v : ℕ) : Decidable (held b st i v) := by
  unfold held; infer_instance
def hold (st : Fin n → ℕ) (v : ℕ) : ℕ := (Finset.univ.filter fun i => held b st i v).card
def iter (L : ℕ) (st : Fin n → ℕ) : Fin n → ℕ := (step b)^[L] st
def Inv (st : Fin n → ℕ) : Prop := ∀ v, hold b st v ≤ 3 ∧ (0 < hold b st v → deg b st v = 0)
theorem step_active {st : Fin n → ℕ} {i : Fin n} (h : step b st i = 1) : st i = 1 := by
  unfold step at h; split_ifs at h with h1 <;> first | exact h1 | omega
theorem deg_step_le (st : Fin n → ℕ) (v : ℕ) : deg b (step b st) v ≤ deg b st v := by
  unfold deg
  apply Finset.card_le_card
  intro p hp
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp ⊢
  exact ⟨step_active b hp.1, hp.2⟩
theorem step_inv {st : Fin n → ℕ} (h : Inv b st) : Inv b (step b st) := by
  classical
  intro v
  obtain ⟨h1, h2⟩ := h v
  by_cases hl : deg b st v ≤ 3
  ·
    have hd : deg b (step b st) v = 0 := by
      unfold deg
      rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
      rintro ⟨i, t⟩ - ⟨ha, hb⟩
      have ha' := step_active b ha
      unfold step at ha
      rw [if_pos ha'] at ha
      fin_cases t
      · simp only [Fin.zero_eta] at hb; rw [hb, if_pos hl] at ha; omega
      · simp only [Fin.mk_one] at hb
        split_ifs at ha with q1 q2
        · omega
        · omega
        · exact q2 (hb ▸ hl)
    refine ⟨?_, fun _ => hd⟩
    by_cases hz : hold b st v = 0
    ·
      have hsub : hold b (step b st) v ≤ deg b st v := by
        unfold hold deg
        refine Finset.card_le_card_of_injOn
          (fun i => (i, if step b st i = 2 then (0 : Fin 2) else 1)) ?_ ?_
        · intro i hi
          simp only [Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_ofPred_eq] at hi ⊢
          have hnot : ¬ held b st i v := by
            intro hh
            have : i ∈ Finset.univ.filter fun i => held b st i v := by simp [hh]
            unfold hold at hz; rw [Finset.card_eq_zero] at hz; rw [hz] at this; simp at this
          have ha : st i = 1 := by
            by_contra ha
            apply hnot
            have e : step b st i = st i := by unfold step; rw [if_neg ha]
            unfold held at hi ⊢; rw [e] at hi; exact hi
          refine ⟨ha, ?_⟩
          rcases hi with ⟨h2, hb⟩ | ⟨h3, hb⟩
          · rw [if_pos h2]; exact hb
          · rw [if_neg (by omega)]; exact hb
        · intro i _ i' _ he
          simp only [Prod.mk.injEq] at he; exact he.1
      omega
    · have hz' : deg b st v = 0 := h2 (Nat.pos_of_ne_zero hz)
      have heq : hold b (step b st) v = hold b st v := by
        unfold hold; congr 1; ext i
        simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        unfold held step
        by_cases ha : st i = 1
        · have hb0 : b i 0 ≠ v := by
            intro e
            have : (i, (0 : Fin 2)) ∈ Finset.univ.filter
                (fun p : Fin n × Fin 2 => st p.1 = 1 ∧ b p.1 p.2 = v) := by simp [ha, e]
            unfold deg at hz'; rw [Finset.card_eq_zero] at hz'; rw [hz'] at this; simp at this
          have hb1 : b i 1 ≠ v := by
            intro e
            have : (i, (1 : Fin 2)) ∈ Finset.univ.filter
                (fun p : Fin n × Fin 2 => st p.1 = 1 ∧ b p.1 p.2 = v) := by simp [ha, e]
            unfold deg at hz'; rw [Finset.card_eq_zero] at hz'; rw [hz'] at this; simp at this
          simp only [ha, if_true]
          split_ifs <;> simp_all
        · simp only [ha, if_false]
      omega
  ·
    have heq : hold b (step b st) v = hold b st v := by
      unfold hold; congr 1; ext i
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      unfold held step
      by_cases ha : st i = 1
      · simp only [ha, if_true]
        split_ifs with q1 q2
        · constructor
          · rintro (⟨-, e⟩ | ⟨h, -⟩)
            · exact absurd (e ▸ q1) hl
            · omega
          · rintro (⟨h, -⟩ | ⟨h, -⟩) <;> omega
        · constructor
          · rintro (⟨h, -⟩ | ⟨-, e⟩)
            · omega
            · exact absurd (e ▸ q2) hl
          · rintro (⟨h, -⟩ | ⟨h, -⟩) <;> omega
        · constructor
          · rintro (⟨h, -⟩ | ⟨h, -⟩) <;> omega
          · rintro (⟨h, -⟩ | ⟨h, -⟩) <;> omega
      · simp only [ha, if_false]
    refine ⟨heq ▸ h1, fun hp => ?_⟩
    have := h2 (heq ▸ hp)
    have := deg_step_le b st v
    omega
theorem inv_init (st : Fin n → ℕ) (h : ∀ i, st i ≤ 1) : Inv b st := by
  intro v
  have : hold b st v = 0 := by
    unfold hold; rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    intro i _ hh; unfold held at hh; have := h i; omega
  rw [this]; simp
theorem inv_iter (st : Fin n → ℕ) (h : ∀ i, st i ≤ 1) (L : ℕ) : Inv b (iter b L st) := by
  induction L with
  | zero => exact inv_init b st h
  | succ L ih =>
    unfold iter; rw [Function.iterate_succ_apply']; exact step_inv b ih
def nAct (st : Fin n → ℕ) : ℕ := (Finset.univ.filter fun i => st i = 1).card
def binsOf (F : Finset (Fin n)) : Finset ℕ := F.biUnion fun i => {b i 0, b i 1}
theorem step_nAct (s : ℕ) (st : Fin n → ℕ)
    (hG : ∀ F : Finset (Fin n), (∀ i ∈ F, st i = 1) → F.card ≤ (binsOf b F).card + s) :
    2 * nAct (step b st) ≤ nAct st + 2 * s := by
  classical
  set F := Finset.univ.filter fun i => step b st i = 1 with hF
  have hFa : ∀ i ∈ F, st i = 1 := fun i hi => step_active b (Finset.mem_filter.1 hi).2
  have hheavy : ∀ i ∈ F, 4 ≤ deg b st (b i 0) ∧ 4 ≤ deg b st (b i 1) := by
    intro i hi
    have h1 := (Finset.mem_filter.1 hi).2
    have ha := hFa i hi
    unfold step at h1; rw [if_pos ha] at h1
    split_ifs at h1 with q1 q2 <;> omega
  set B := binsOf b F
  have hB4 : ∀ v ∈ B, 4 ≤ deg b st v := by
    intro v hv
    simp only [B, binsOf, Finset.mem_biUnion, Finset.mem_insert, Finset.mem_singleton] at hv
    obtain ⟨i, hi, rfl | rfl⟩ := hv
    · exact (hheavy i hi).1
    · exact (hheavy i hi).2
  set P := Finset.univ.filter fun p : Fin n × Fin 2 => st p.1 = 1 with hP
  have hPcard : P.card = 2 * nAct st := by
    have : P = (Finset.univ.filter fun i => st i = 1) ×ˢ (Finset.univ : Finset (Fin 2)) := by
      ext ⟨i, t⟩; simp [P]
    rw [this, Finset.card_product]; simp [nAct]; ring
  have hsum : ∑ v ∈ B, deg b st v ≤ P.card := by
    have : ∑ v ∈ B, deg b st v = (P.filter fun p => b p.1 p.2 ∈ B).card := by
      rw [Finset.card_eq_sum_card_fiberwise (f := fun p => b p.1 p.2) (t := B)]
      · refine Finset.sum_congr rfl fun v _ => ?_
        unfold deg; congr 1; ext p
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, P]
        constructor
        · rintro ⟨h1, h2⟩; exact ⟨⟨h1, h2 ▸ ‹v ∈ B›⟩, h2⟩
        · rintro ⟨⟨h1, -⟩, h2⟩; exact ⟨h1, h2⟩
      · intro p hp; exact (Finset.mem_filter.1 hp).2
    rw [this]; exact Finset.card_le_card (Finset.filter_subset _ _)
  have h4B : 4 * B.card ≤ ∑ v ∈ B, deg b st v := by
    have := Finset.card_nsmul_le_sum B (deg b st) 4 hB4
    simpa [mul_comm] using this
  have hFG : F.card ≤ B.card + s := hG F hFa
  have : nAct (step b st) = F.card := rfl
  omega
theorem active_iter_le (s : ℕ) (st : Fin n → ℕ)
    (hG : ∀ F : Finset (Fin n), (∀ i ∈ F, st i = 1) → F.card ≤ (binsOf b F).card + s)
    (L : ℕ) (hL : n < 2 ^ L) : nAct (iter b L st) ≤ 2 * s := by
  have hmono : ∀ ℓ i, iter b ℓ st i = 1 → st i = 1 := by
    intro ℓ
    induction ℓ with
    | zero => intro i h; exact h
    | succ ℓ ih =>
      intro i h; unfold iter at h; rw [Function.iterate_succ_apply'] at h
      exact ih i (step_active b h)
  have key : ∀ ℓ, 2 ^ ℓ * nAct (iter b ℓ st) + 2 * s ≤ nAct st + 2 * s * 2 ^ ℓ := by
    intro ℓ
    induction ℓ with
    | zero => simp [iter]
    | succ ℓ ih =>
      have hs := step_nAct b s (iter b ℓ st) (fun F hF => hG F (fun i hi => hmono ℓ i (hF i hi)))
      have e : iter b (ℓ + 1) st = step b (iter b ℓ st) := by
        unfold iter; rw [Function.iterate_succ_apply']
      rw [e, pow_succ]
      nlinarith [Nat.one_le_two_pow (n := ℓ)]
  have h0 : nAct st ≤ n := by
    unfold nAct
    exact (Finset.card_filter_le _ _).trans (by simp)
  have := key L
  by_contra hc
  push Not at hc
  have : 2 ^ L * (2 * s + 1) ≤ 2 ^ L * nAct (iter b L st) := Nat.mul_le_mul_left _ hc
  nlinarith
end OblivRAMLib.CkPeel
end
section
set_option autoImplicit false
namespace SmallX.PPeel
open OblivCircuit OptCompactLib SmallX.Pack SmallX.PORP SmallX.PSort SmallX.PScan SmallX.PGC
open OblivRAMLib.CkPeel Finset
variable {w : ℕ}
def mk6 (a0 a1 a2 a3 a4 a5 : ℕ) : ℕ → ℕ := fun i =>
  if i = 0 then a0 else if i = 1 then a1 else if i = 2 then a2 else if i = 3 then a3
  else if i = 4 then a4 else if i = 5 then a5 else 0
variable {K : ℕ}
def qOf (x : Fin (2 ^ (K + 1))) : Fin (2 ^ K) :=
  ⟨x.val / 2, by
    have h1 := x.2
    have h2 : 2 ^ (K + 1) = 2 * 2 ^ K := by ring
    omega⟩
def tOf (x : Fin (2 ^ (K + 1))) : Fin 2 := ⟨x.val % 2, Nat.mod_lt _ (by norm_num)⟩
def recR (bn : Fin (2 ^ K) → Fin 2 → ℕ) (P st : Fin (2 ^ K) → ℕ) (x : Fin (2 ^ (K + 1))) : ℕ → ℕ :=
  mk6 x.val (bn (qOf x) (tOf x)) (st (qOf x)) 0 0 (P (qOf x))
def kk1 (z : ℕ) (f : ℕ → ℕ) : ℕ := f 1 * 2 ^ z + f 0
def kk2 (z : ℕ) (f : ℕ → ℕ) : ℕ := f 1 * 2 ^ z + (2 ^ z - 1 - f 0)
def actA (f : ℕ → ℕ) : Bool := decide (f 2 = 1)
def newSt (s d0 d1 : ℕ) : ℕ := if s = 1 then (if d0 ≤ 3 then 2 else if d1 ≤ 3 then 3 else 1) else s
def pairF (z : ℕ) (f : ℕ → ℕ) (r : ℕ) : ℕ :=
  pk z 6 (mk6 (ent z (f r) 0) (ent z (f r) 1)
    (newSt (ent z (f r) 2) (ent z (f (r - r % 2)) 3 + ent z (f (r - r % 2)) 4 - 1)
      (ent z (f (r - r % 2 + 1)) 3 + ent z (f (r - r % 2 + 1)) 4 - 1)) 0 0 (ent z (f r) 5))
noncomputable def roundC (z β K base sc : ℕ) (hsc : ∀ u, sc ≠ base + u) : Circuit (Word w) :=
  gcC z β (K + 1) base sc hsc (kk1 z) actA 3 ++ gcC z β (K + 1) base sc hsc (kk2 z) actA 4 ++
    lmapC (z * 8) (2 ^ β) sc base hsc (pairF z) (2 ^ (K + 1 - β))
theorem mk6_lt (z a0 a1 a2 a3 a4 a5 : ℕ) (h0 : a0 < 2 ^ z) (h1 : a1 < 2 ^ z) (h2 : a2 < 2 ^ z)
    (h3 : a3 < 2 ^ z) (h4 : a4 < 2 ^ z) (h5 : a5 < 2 ^ z) (i : ℕ) : mk6 a0 a1 a2 a3 a4 a5 i < 2 ^ z := by
  unfold mk6; split_ifs <;> first | assumption | exact Nat.two_pow_pos z
section count
variable {N : ℕ} (z : ℕ) (r : Fin N → ℕ → ℕ) (bin sv : Fin N → ℕ)
theorem cnt_kk1 (hN : N ≤ 2 ^ z) (h0 : ∀ y, r y 0 = y.val) (h1 : ∀ y, r y 1 = bin y)
    (h2 : ∀ y, r y 2 = sv y) (x : Fin N) :
    cntG z (kk1 z) actA r x = (univ.filter fun y => bin y = bin x ∧ y ≤ x ∧ sv y = 1).card := by
  unfold cntG; congr 1; apply filter_congr; intro y _
  simp only [kk1, actA, h0, h1, h2, decide_eq_true_eq]
  rw [div_lex _ _ _ (lt_of_lt_of_le y.2 hN), div_lex _ _ _ (lt_of_lt_of_le x.2 hN)]
  constructor
  · rintro ⟨hb, hle, ha⟩
    refine ⟨hb, ?_, ha⟩
    rw [hb] at hle
    exact Fin.le_iff_val_le_val.2 (by omega)
  · rintro ⟨hb, hle, ha⟩
    refine ⟨hb, ?_, ha⟩
    rw [hb]; have := Fin.le_iff_val_le_val.1 hle; omega
theorem cnt_kk2 (hN : N ≤ 2 ^ z) (h0 : ∀ y, r y 0 = y.val) (h1 : ∀ y, r y 1 = bin y)
    (h2 : ∀ y, r y 2 = sv y) (x : Fin N) :
    cntG z (kk2 z) actA r x = (univ.filter fun y => bin y = bin x ∧ x ≤ y ∧ sv y = 1).card := by
  unfold cntG; congr 1; apply filter_congr; intro y _
  simp only [kk2, actA, h0, h1, h2, decide_eq_true_eq]
  have hy := lt_of_lt_of_le y.2 hN
  have hx := lt_of_lt_of_le x.2 hN
  rw [div_lex _ _ _ (by omega), div_lex _ _ _ (by omega)]
  constructor
  · rintro ⟨hb, hle, ha⟩
    refine ⟨hb, ?_, ha⟩
    rw [hb] at hle
    exact Fin.le_iff_val_le_val.2 (by omega)
  · rintro ⟨hb, hle, ha⟩
    refine ⟨hb, ?_, ha⟩
    rw [hb]; have := Fin.le_iff_val_le_val.1 hle; omega
theorem cnt_sum (x : Fin N) (v : ℕ) :
    (univ.filter fun y => bin y = v ∧ y ≤ x ∧ sv y = 1).card +
      (univ.filter fun y => bin y = v ∧ x ≤ y ∧ sv y = 1).card =
    (univ.filter fun y => bin y = v ∧ sv y = 1).card + (if bin x = v ∧ sv x = 1 then 1 else 0) := by
  classical
  rw [← card_union_add_card_inter]
  congr 1
  · congr 1; ext y; simp only [mem_union, mem_filter, mem_univ, true_and]
    constructor
    · rintro (⟨a, _, c⟩ | ⟨a, _, c⟩) <;> exact ⟨a, c⟩
    · rintro ⟨a, c⟩
      rcases le_total y x with h | h
      · exact Or.inl ⟨a, h, c⟩
      · exact Or.inr ⟨a, h, c⟩
  · have : (univ.filter fun y => bin y = v ∧ y ≤ x ∧ sv y = 1) ∩
        (univ.filter fun y => bin y = v ∧ x ≤ y ∧ sv y = 1) =
        (univ.filter fun y => y = x ∧ (bin x = v ∧ sv x = 1)) := by
      ext y; simp only [mem_inter, mem_filter, mem_univ, true_and]
      constructor
      · rintro ⟨⟨a, b, c⟩, ⟨_, d, _⟩⟩
        have := le_antisymm b d; subst this; exact ⟨rfl, a, c⟩
      · rintro ⟨rfl, a, c⟩; exact ⟨⟨a, le_rfl, c⟩, ⟨a, le_rfl, c⟩⟩
    rw [this, filter_and, filter_eq' univ x]
    by_cases h : bin x = v ∧ sv x = 1
    · rw [if_pos h, filter_true_of_mem (fun _ _ => h)]; simp
    · rw [if_neg h, filter_false_of_mem (fun _ _ => h)]; simp
end count
theorem deg_inc (bn : Fin (2 ^ K) → Fin 2 → ℕ) (st : Fin (2 ^ K) → ℕ) (v : ℕ) :
    (univ.filter fun y : Fin (2 ^ (K + 1)) => bn (qOf y) (tOf y) = v ∧ st (qOf y) = 1).card =
      deg bn st v := by
  classical
  unfold deg
  have hK : 2 ^ (K + 1) = 2 * 2 ^ K := by ring
  refine card_nbij' (fun y => (qOf y, tOf y))
    (fun p => ⟨2 * p.1.val + p.2.val, by have := p.1.2; have := p.2.2; omega⟩) ?_ ?_ ?_ ?_
  · intro y hy
    simp only [coe_filter, mem_univ, true_and, Set.mem_ofPred_eq] at hy ⊢
    exact ⟨hy.2, hy.1⟩
  · intro p hp
    simp only [coe_filter, mem_univ, true_and, Set.mem_ofPred_eq] at hp ⊢
    have hq : qOf (K := K) ⟨2 * p.1.val + p.2.val, by have := p.1.2; have := p.2.2; omega⟩ = p.1 := by
      apply Fin.ext; simp only [qOf]; have := p.2.2; omega
    have ht : tOf (K := K) ⟨2 * p.1.val + p.2.val, by have := p.1.2; have := p.2.2; omega⟩ = p.2 := by
      apply Fin.ext; simp only [tOf]; have := p.2.2; omega
    rw [hq, ht]; exact ⟨hp.2, hp.1⟩
  · intro y _; apply Fin.ext; simp only [qOf, tOf]; omega
  · intro p _
    apply Prod.ext
    · apply Fin.ext; simp only [qOf]; have := p.2.2; omega
    · apply Fin.ext; simp only [tOf]; have := p.2.2; omega
theorem recR_0 (bn : Fin (2 ^ K) → Fin 2 → ℕ) (P st : Fin (2 ^ K) → ℕ) (x : Fin (2 ^ (K + 1))) :
    recR bn P st x 0 = x.val := rfl
theorem recR_2 (bn : Fin (2 ^ K) → Fin 2 → ℕ) (P st : Fin (2 ^ K) → ℕ) (x : Fin (2 ^ (K + 1))) :
    recR bn P st x 2 = st (qOf x) := rfl
theorem round_wr (z β base sc : ℕ) (hsc : ∀ u, sc ≠ base + u) (hβ1 : 1 ≤ β) (hβK : β ≤ K + 1)
    (hbw : z * 8 * 2 ^ β ≤ w) (hKz : 2 ^ (K + 1) < 2 ^ z)
    (bn : Fin (2 ^ K) → Fin 2 → ℕ) (P st : Fin (2 ^ K) → ℕ) (hbn : ∀ q t, bn q t < 2 ^ z)
    (hP : ∀ q, P q < 2 ^ z) (hst : ∀ q, st q ≤ 3)
    (mem : ℕ → Word w) (hm : mem sc = Word.zero w) :
    runD (roundC (w := w) z β K base sc hsc)
      (wrF (z * 8) (2 ^ β) base (2 ^ (K + 1)) (fun x => pk z 6 (recR bn P st x)) mem) =
    wrF (z * 8) (2 ^ β) base (2 ^ (K + 1)) (fun x => pk z 6 (recR bn P (step bn st) x)) mem := by
  classical
  have hZ4 : 4 ≤ 2 ^ z := by
    have hzK : K + 1 < z := (Nat.pow_lt_pow_iff_right (by norm_num)).1 hKz
    calc 4 = 2 ^ 2 := rfl
      _ ≤ 2 ^ z := Nat.pow_le_pow_right (by norm_num) (by omega)
  have hcardZ : ∀ (S : Finset (Fin (2 ^ (K + 1)))), S.card < 2 ^ z := fun S =>
    lt_of_le_of_lt (le_trans (card_le_univ S) (by simp)) hKz
  have hrZ0 : ∀ x i, recR bn P st x i < 2 ^ z := fun x i =>
    mk6_lt z _ _ _ _ _ _ (lt_trans x.2 hKz) (hbn _ _) (by have := hst (qOf x); omega)
      (Nat.two_pow_pos z) (Nat.two_pow_pos z) (hP _) i
  have hkk1 : ∀ f f' : ℕ → ℕ, (∀ i < 6, f i = f' i) → kk1 z f = kk1 z f' := fun f f' h => by
    unfold kk1; rw [h 0 (by norm_num), h 1 (by norm_num)]
  have hkk2 : ∀ f f' : ℕ → ℕ, (∀ i < 6, f i = f' i) → kk2 z f = kk2 z f' := fun f f' h => by
    unfold kk2; rw [h 0 (by norm_num), h 1 (by norm_num)]
  have hactA : ∀ f f' : ℕ → ℕ, (∀ i < 6, f i = f' i) → actA f = actA f' := fun f f' h => by
    unfold actA; rw [h 2 (by norm_num)]
  set bin : Fin (2 ^ (K + 1)) → ℕ := fun y => bn (qOf y) (tOf y) with hbin
  set sv : Fin (2 ^ (K + 1)) → ℕ := fun y => st (qOf y) with hsv
  set r0 := recR bn P st with hr0
  set c : Fin (2 ^ (K + 1)) → ℕ := fun x => cntG z (kk1 z) actA r0 x with hc
  have s1 := gc_wr z β (K + 1) base sc hsc (kk1 z) actA 3 (by norm_num) (by norm_num) hβK hbw hKz
    r0 (fun x => rfl) hrZ0 hkk1 hactA
    (fun x => by
      show bn _ _ * 2 ^ z + x.val < 2 ^ z * 2 ^ z
      have := lt_trans x.2 hKz
      have : bn (qOf x) (tOf x) * 2 ^ z + 2 ^ z ≤ 2 ^ z * 2 ^ z := by
        have := Nat.mul_le_mul_right (2 ^ z) (Nat.succ_le_of_lt (hbn (qOf x) (tOf x)))
        rw [Nat.succ_mul] at this; exact this
      omega)
    (fun x y h => by
      have h' : bn (qOf x) (tOf x) * 2 ^ z + x.val = bn (qOf y) (tOf y) * 2 ^ z + y.val := h
      have e := congrArg (· % 2 ^ z) h'
      simp only [Nat.mul_comm _ (2 ^ z), Nat.mul_add_mod, Nat.mod_eq_of_lt (lt_trans x.2 hKz),
        Nat.mod_eq_of_lt (lt_trans y.2 hKz)] at e
      exact Fin.ext e) mem hm
  set r1 : Fin (2 ^ (K + 1)) → ℕ → ℕ := fun x => Function.update (r0 x) 3 (c x) with hr1
  have hr1Z : ∀ x i, r1 x i < 2 ^ z := fun x i => by
    simp only [hr1]
    by_cases hi : i = 3
    · subst hi; simp only [Function.update_self]; exact hcardZ _
    · rw [Function.update_of_ne hi]; exact hrZ0 x i
  set d : Fin (2 ^ (K + 1)) → ℕ := fun x => cntG z (kk2 z) actA r1 x with hd
  have s2 := gc_wr z β (K + 1) base sc hsc (kk2 z) actA 4 (by norm_num) (by norm_num) hβK hbw hKz
    r1 (fun x => rfl) hr1Z hkk2 hactA
    (fun x => by
      show bn _ _ * 2 ^ z + (2 ^ z - 1 - x.val) < 2 ^ z * 2 ^ z
      have := (Nat.mul_lt_mul_right (Nat.two_pow_pos z)).2 (hbn (qOf x) (tOf x))
      have : bn (qOf x) (tOf x) * 2 ^ z + 2 ^ z ≤ 2 ^ z * 2 ^ z := by
        have := Nat.mul_le_mul_right (2 ^ z) (Nat.succ_le_of_lt (hbn (qOf x) (tOf x)))
        rw [Nat.succ_mul] at this; exact this
      omega)
    (fun x y h => by
      have h' : bn (qOf x) (tOf x) * 2 ^ z + (2 ^ z - 1 - x.val) =
          bn (qOf y) (tOf y) * 2 ^ z + (2 ^ z - 1 - y.val) := h
      have e := congrArg (· % 2 ^ z) h'
      have hx := lt_trans x.2 hKz; have hy := lt_trans y.2 hKz
      simp only [Nat.mul_comm _ (2 ^ z), Nat.mul_add_mod] at e
      rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at e
      exact Fin.ext (by omega)) mem hm
  set r2 : Fin (2 ^ (K + 1)) → ℕ → ℕ := fun x => Function.update (r1 x) 4 (d x) with hr2
  have hr2Z : ∀ x i, r2 x i < 2 ^ z := fun x i => by
    simp only [hr2]
    by_cases hi : i = 4
    · subst hi; simp only [Function.update_self]; exact hcardZ _
    · rw [Function.update_of_ne hi]; exact hr1Z x i
  have hcnt : ∀ x, sv x = 1 → r2 x 3 + r2 x 4 - 1 = deg bn st (bin x) := by
    intro x hx
    have e3 : r2 x 3 = c x := by simp [hr2, hr1]
    have e4 : r2 x 4 = d x := by simp [hr2]
    rw [e3, e4, hc, hd]
    simp only
    rw [cnt_kk1 z r0 bin sv hKz.le (fun _ => rfl) (fun _ => rfl) (fun _ => rfl),
      cnt_kk2 z r1 bin sv hKz.le (fun _ => by simp [hr1]; rfl) (fun _ => by simp [hr1]; rfl)
        (fun _ => by simp [hr1]; rfl), cnt_sum, if_pos ⟨rfl, hx⟩, ← deg_inc bn st (bin x)]
    simp only [Nat.add_sub_cancel]
    rfl
  have hN : 2 ^ (K + 1) = 2 ^ (K + 1 - β) * 2 ^ β := by rw [← pow_add]; congr 1; omega
  have s3 := lmap_wr (z * 8) (2 ^ β) sc base (2 ^ (K + 1)) (2 ^ (K + 1 - β)) hsc (pairF z)
    (Nat.two_pow_pos β) hbw hN (fun x => pk z 6 (r2 x))
    (fun x => lt_of_lt_of_le (pk_lt z 6 _) (Nat.pow_le_pow_right (by norm_num) (by omega)))
    (fun f r => lt_of_lt_of_le (pk_lt z 6 _) (Nat.pow_le_pow_right (by norm_num) (by omega))) mem hm
  unfold roundC
  rw [runD_append, runD_append, s1]
  simp only [← hc]
  rw [s2, s3]
  congr 1; funext x
  set B := 2 ^ β with hBdef
  have hB2 : 2 ∣ B := by
    rw [hBdef]; exact dvd_pow_self 2 (by omega)
  have hBpos : 0 < B := Nat.two_pow_pos β
  have hNB : B ∣ 2 ^ (K + 1) := by rw [hBdef]; exact Nat.pow_dvd_pow 2 hβK
  have hwd : ∀ j, j < B → ∀ (hj : x.val / B * B + j < 2 ^ (K + 1)),
      wd B (fun x => pk z 6 (r2 x)) (x.val / B) j = pk z 6 (r2 ⟨x.val / B * B + j, hj⟩) := by
    intro j hj hj'; unfold wd; rw [dif_pos ⟨hj, hj'⟩]
  have hdm := Nat.div_add_mod' x.val B
  have hmod2 : x.val % B % 2 = x.val % 2 := Nat.mod_mod_of_dvd _ hB2
  have hmB := Nat.mod_lt x.val hBpos
  have hev : (x.val / B * B) % 2 = 0 := Nat.mod_eq_zero_of_dvd (Dvd.dvd.mul_left hB2 _)
  have hBev : B % 2 = 0 := Nat.mod_eq_zero_of_dvd hB2
  have hNev : (2 ^ (K + 1)) % 2 = 0 := Nat.mod_eq_zero_of_dvd (dvd_pow_self 2 (by omega))
  have hNx := x.2
  have hlast : x.val / B * B + B ≤ 2 ^ (K + 1) := by
    obtain ⟨m, hm'⟩ := hNB
    have hNx' : x.val < m * B := by rw [Nat.mul_comm, ← hm']; exact x.2
    have h1 : x.val / B < m := (Nat.div_lt_iff_lt_mul hBpos).2 hNx'
    have := Nat.mul_le_mul_right B (Nat.succ_le_of_lt h1)
    rw [Nat.succ_mul] at this
    calc x.val / B * B + B ≤ m * B := this
      _ = 2 ^ (K + 1) := by rw [Nat.mul_comm, ← hm']
  generalize hA : x.val / B * B = A at hdm hev hlast hwd
  generalize hr : x.val % B = rr at hdm hmod2 hmB
  have e0 : wd B (fun x => pk z 6 (r2 x)) (x.val / B) rr = pk z 6 (r2 x) := by
    rw [hwd rr hmB (by omega)]; congr
  have hp0 : A + (rr - rr % 2) < 2 ^ (K + 1) := by omega
  have hp1 : A + (rr - rr % 2 + 1) < 2 ^ (K + 1) := by omega
  have e1 := hwd (rr - rr % 2) (by omega) hp0
  have e2 := hwd (rr - rr % 2 + 1) (by omega) hp1
  show pairF z (wd B (fun x => pk z 6 (r2 x)) (x.val / B)) (x.val % B) = _
  rw [hr]
  unfold pairF
  rw [e0, e1, e2]
  have hdec : ∀ y, ∀ i < 6, ent z (pk z 6 (r2 y)) i = r2 y i := fun y i hi => by
    rw [ent_pk6 z _ i hi, Nat.mod_eq_of_lt (hr2Z y i)]
  rw [hdec _ 0 (by norm_num), hdec _ 1 (by norm_num), hdec _ 2 (by norm_num), hdec _ 5 (by norm_num),
    hdec _ 3 (by norm_num), hdec _ 4 (by norm_num), hdec _ 3 (by norm_num), hdec _ 4 (by norm_num)]
  apply pk6_congr; intro i hi
  have f0 : ∀ y, r2 y 0 = y.val := fun y => by simp [hr2, hr1]; rfl
  have f1 : ∀ y, r2 y 1 = bin y := fun y => by simp [hr2, hr1]; rfl
  have f2 : ∀ y, r2 y 2 = sv y := fun y => by simp [hr2, hr1]; rfl
  have f5 : ∀ y, r2 y 5 = P (qOf y) := fun y => by simp [hr2, hr1]; rfl
  set y0 : Fin (2 ^ (K + 1)) := ⟨A + (rr - rr % 2), hp0⟩
  set y1 : Fin (2 ^ (K + 1)) := ⟨A + (rr - rr % 2 + 1), hp1⟩
  have hq0 : qOf y0 = qOf x := Fin.ext (by simp only [qOf, y0]; omega)
  have hq1 : qOf y1 = qOf x := Fin.ext (by simp only [qOf, y1]; omega)
  have ht0 : tOf y0 = 0 := Fin.ext (by simp only [tOf, y0]; omega)
  have ht1 : tOf y1 = 1 := Fin.ext (by simp only [tOf, y1]; omega)
  have hns : newSt (r2 x 2) (r2 y0 3 + r2 y0 4 - 1) (r2 y1 3 + r2 y1 4 - 1) = step bn st (qOf x) := by
    rw [f2]; simp only [hsv]
    unfold newSt step
    by_cases ha : st (qOf x) = 1
    · have a0 : sv y0 = 1 := by simp only [hsv, hq0]; exact ha
      have a1 : sv y1 = 1 := by simp only [hsv, hq1]; exact ha
      rw [hcnt y0 a0, hcnt y1 a1]
      simp only [hbin, hq0, hq1, ht0, ht1, ha, if_true]
    · rw [if_neg ha, if_neg ha]
  rw [hns, f0, f1, f5]
  rfl
noncomputable def roundsC (z β K base sc : ℕ) (hsc : ∀ u, sc ≠ base + u) : ℕ → Circuit (Word w)
  | 0 => []
  | R + 1 => roundsC z β K base sc hsc R ++ roundC z β K base sc hsc
theorem step_le3' (bn : Fin (2 ^ K) → Fin 2 → ℕ) (st : Fin (2 ^ K) → ℕ) (h : ∀ q, st q ≤ 3) (q : Fin (2 ^ K)) :
    step bn st q ≤ 3 := by
  unfold step; split_ifs <;> first | omega | exact h q
theorem iter_le3 (bn : Fin (2 ^ K) → Fin 2 → ℕ) (st : Fin (2 ^ K) → ℕ) (h : ∀ q, st q ≤ 3) :
    ∀ R q, iter bn R st q ≤ 3
  | 0, q => h q
  | R + 1, q => by
    unfold iter; rw [Function.iterate_succ_apply']
    exact step_le3' bn _ (iter_le3 bn st h R) q
theorem rounds_wr (z β base sc : ℕ) (hsc : ∀ u, sc ≠ base + u) (hβ1 : 1 ≤ β) (hβK : β ≤ K + 1)
    (hbw : z * 8 * 2 ^ β ≤ w) (hKz : 2 ^ (K + 1) < 2 ^ z)
    (bn : Fin (2 ^ K) → Fin 2 → ℕ) (P st : Fin (2 ^ K) → ℕ) (hbn : ∀ q t, bn q t < 2 ^ z)
    (hP : ∀ q, P q < 2 ^ z) (hst : ∀ q, st q ≤ 3)
    (mem : ℕ → Word w) (hm : mem sc = Word.zero w) : ∀ R,
    runD (roundsC (w := w) z β K base sc hsc R)
      (wrF (z * 8) (2 ^ β) base (2 ^ (K + 1)) (fun x => pk z 6 (recR bn P st x)) mem) =
    wrF (z * 8) (2 ^ β) base (2 ^ (K + 1)) (fun x => pk z 6 (recR bn P (iter bn R st) x)) mem
  | 0 => rfl
  | R + 1 => by
    simp only [roundsC]
    rw [runD_append, rounds_wr z β base sc hsc hβ1 hβK hbw hKz bn P st hbn hP hst mem hm R,
      round_wr z β base sc hsc hβ1 hβK hbw hKz bn P _ hbn hP (iter_le3 bn st hst R) mem hm]
    congr 2; funext x; congr 2
    unfold iter; rw [Function.iterate_succ_apply']
end SmallX.PPeel
end
section
namespace OblivRAMLib.ScanHT
open OblivRAM OblivHT
variable {w : ℕ}
abbrev Rg (w : ℕ) := Regs w 1021
def iP : Fin (1021 + 3) := 3
def iI : Fin (1021 + 3) := 4
def iV0 : Fin (1021 + 3) := 5
def iV1 : Fin (1021 + 3) := 6
def iV2 : Fin (1021 + 3) := 7
def iF : Fin (1021 + 3) := 8
def iA : Fin (1021 + 3) := 9
def one (w : ℕ) : Word w := Word.ofNat w 1
def mt (r : Rg w) : Prop := r iV0 = one w ∧ r iV1 = r 1 ∧ r 2 = one w
instance instFlatX10 (r : Rg w) : Decidable (mt r) := by unfold mt; infer_instance
def afterW (r : Rg w) : Rg w :=
  Function.update (Function.update (Function.update (Function.update r
    iF (if mt r then one w else r iF)) iA (if mt r then r iV2 else r iA))
    iI (Word.ofNat w ((r iI).val + 1))) iP (Word.zero w)
def rd (r : Rg w) (i : Fin (1021 + 3)) (p : ℕ) (v : Word w) : Rg w :=
  Function.update (Function.update r i v) iP (Word.ofNat w p)
theorem ofNat_val {a : ℕ} (h : a < 2 ^ w) : (Word.ofNat w a).val = a := Nat.mod_eq_of_lt h
theorem ofNat_ne {a b : ℕ} (ha : a < 2 ^ w) (hb : b < 2 ^ w) (h : a ≠ b) :
    Word.ofNat w a ≠ Word.ofNat w b := by
  intro h'; apply h; have := congrArg Fin.val h'; rwa [ofNat_val ha, ofNat_val hb] at this
def MemInv {n : ℕ} (X U : Fin n → Elem w) (m : Mem w) : Prop :=
  ∀ i : Fin n, m (3 * i) = encElem (U i) 0 ∧ m (3 * i + 1) = encElem (X i) 1 ∧
    m (3 * i + 2) = encElem (X i) 2
theorem low_ne {i : Fin (1021 + 3)} (hi : i.val < 3) (j : Fin (1021 + 3)) (hj : 3 ≤ j.val) : i ≠ j := by
  intro h; subst h; omega
@[simp] theorem rd_low (r : Rg w) (i : Fin (1021 + 3)) (p : ℕ) (v : Word w) (x : Fin (1021 + 3))
    (hx : x.val < 3) (hi : 3 ≤ i.val) : rd r i p v x = r x := by
  simp only [rd]
  rw [Function.update_of_ne (low_ne hx iP (by simp [iP])), Function.update_of_ne (low_ne hx i hi)]
@[simp] theorem afterW_low (r : Rg w) (x : Fin (1021 + 3)) (hx : x.val < 3) : afterW r x = r x := by
  simp only [afterW]
  rw [Function.update_of_ne (low_ne hx iP (by simp [iP])), Function.update_of_ne (low_ne hx iI (by simp [iI])),
    Function.update_of_ne (low_ne hx iA (by simp [iA])), Function.update_of_ne (low_ne hx iF (by simp [iF]))]
@[simp] theorem rd_P (r : Rg w) (i : Fin (1021 + 3)) (p : ℕ) (v : Word w) :
    rd r i p v iP = Word.ofNat w p := by simp [rd]
section func
variable {n : ℕ}
theorem unvisited_some (I : Fin n → Elem w) (Q : List (Option (Word w))) (i : Fin n) (k v : Word w) :
    unvisited I Q i = some (k, v) ↔ I i = some (k, v) ∧ some k ∉ Q := by
  classical
  unfold unvisited
  rcases h : I i with _ | ⟨k', v'⟩
  · simp
  · simp only
    split_ifs with hq
    · simp only [reduceCtorEq, false_iff, not_and, not_not, Option.some.injEq, Prod.mk.injEq]
      rintro ⟨rfl, rfl⟩; exact hq
    · simp only [Option.some.injEq, Prod.mk.injEq, true_and]
      constructor
      · rintro ⟨rfl, rfl⟩; exact ⟨⟨rfl, rfl⟩, hq⟩
      · rintro ⟨⟨rfl, rfl⟩, -⟩; exact ⟨rfl, rfl⟩
theorem unvisited_nil (I : Fin n → Elem w) : unvisited I [] = I := by
  classical
  funext i; unfold unvisited; rcases I i with _ | ⟨k', v'⟩ <;> simp
theorem queried_snoc (a : OblivHT.Adversary w n) (h : LHist w) (x : Option (Word w) × Trace) :
    queried a (h ++ [x]) = queried a h ++ [a.next h] := by
  unfold queried
  rw [List.length_append, List.length_singleton, List.range_succ, List.map_append]
  congr 1
  · apply List.map_congr_left
    intro i hi
    rw [List.mem_range] at hi
    rw [List.take_append_of_le_length (by omega)]
  · simp
end func
theorem idealLookups_congr {n : ℕ} (a : OblivHT.Adversary w n) :
    ∀ (T : ℕ) (S S' : ℕ → Trace) (h : LHist w),
      (∀ i, h.length < i → i ≤ h.length + T → S i = S' i) →
        idealLookups a S T h = idealLookups a S' T h := by
  intro T
  induction T with
  | zero => intros; rfl
  | succ T ih =>
    intro S S' h hS
    simp only [idealLookups]
    rw [hS (h.length + 1) (by omega) (by omega)]
    apply ih
    intro i hi1 hi2; simp at hi1 hi2; exact hS i (by omega) (by omega)
end OblivRAMLib.ScanHT
end
section
namespace OptBinsSol
open Finset OptBins OblivCircuit
lemma uprob_mono {Ω : Type*} [Fintype Ω] {E F : Ω → Prop} (h : ∀ ω, E ω → F ω) :
    uprob E ≤ uprob F := by
  classical
  unfold uprob
  apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
  exact_mod_cast Finset.card_le_card fun ω hω => by
    simp only [mem_filter, mem_univ, true_and] at hω ⊢; exact h ω hω
end OptBinsSol
end
section
namespace OptBinsSol
open Finset OptBins OblivCircuit
lemma uprob_exists_le {Ω ι : Type*} [Fintype Ω] [Fintype ι] (E : ι → Ω → Prop) :
    uprob (fun ω => ∃ j, E j ω) ≤ ∑ j, uprob (E j) := by
  classical
  unfold uprob
  rw [← Finset.sum_div]
  apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
  have h : (univ.filter fun ω => ∃ j, E j ω) ⊆ univ.biUnion fun j => univ.filter (E j) := by
    intro ω hω
    simp only [mem_filter, mem_univ, true_and, mem_biUnion] at hω ⊢
    exact hω
  have key : (univ.filter fun ω => ∃ j, E j ω).card ≤ ∑ j, (univ.filter (E j)).card :=
    (Finset.card_le_card h).trans Finset.card_biUnion_le
  have key' : ((univ.filter fun ω => ∃ j, E j ω).card : ℝ) ≤
      ∑ j, ((univ.filter (E j)).card : ℝ) := by exact_mod_cast key
  convert key' using 3
  all_goals first | rfl | (ext ω; simp)
end OptBinsSol
end
section
namespace OptBinsSol
open Finset OptBins OblivCircuit
lemma validCuckoo_of_hall {n m s : ℕ} (u v : Fin n → Fin m)
    (h : ∀ S : Finset (Fin n), S.card ≤ (S.image u ∪ S.image v).card + s) :
    ValidCuckoo u v s := by
  classical
  let t : Fin n → Finset (Fin m ⊕ Fin s) := fun i =>
    insert (Sum.inl (u i)) (insert (Sum.inl (v i)) (univ.map Function.Embedding.inr))
  have hall : ∀ S : Finset (Fin n), S.card ≤ (S.biUnion t).card := by
    intro S
    rcases S.eq_empty_or_nonempty with hS | ⟨i0, hi0⟩
    · subst hS; simp
    have hsub : ((S.image u ∪ S.image v).map Function.Embedding.inl) ∪
        (univ.map Function.Embedding.inr) ⊆ S.biUnion t := by
      intro x hx
      rcases Finset.mem_union.mp hx with hx | hx
      · obtain ⟨b, hb, rfl⟩ := Finset.mem_map.mp hx
        rcases Finset.mem_union.mp hb with hb | hb
        · obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hb
          exact Finset.mem_biUnion.mpr ⟨i, hi, by simp [t]⟩
        · obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hb
          exact Finset.mem_biUnion.mpr ⟨i, hi, by simp [t]⟩
      · obtain ⟨c, -, rfl⟩ := Finset.mem_map.mp hx
        exact Finset.mem_biUnion.mpr ⟨i0, hi0, by simp [t]⟩
    have hdisj : Disjoint ((S.image u ∪ S.image v).map Function.Embedding.inl)
        (univ.map Function.Embedding.inr : Finset (Fin m ⊕ Fin s)) := by
      rw [Finset.disjoint_left]
      intro x hx hx'
      simp only [mem_map, Function.Embedding.inl_apply, Function.Embedding.inr_apply,
        mem_univ, true_and] at hx hx'
      obtain ⟨b, -, rfl⟩ := hx
      obtain ⟨c, hc⟩ := hx'
      cases hc
    have := Finset.card_le_card hsub
    rw [Finset.card_union_of_disjoint hdisj, card_map, card_map, card_univ,
      Fintype.card_fin] at this
    exact (h S).trans this
  obtain ⟨f, hfinj, hft⟩ := (Finset.all_card_le_biUnion_card_iff_exists_injective t).mp hall
  refine ⟨fun i => (f i).getLeft?, ?_, ?_, ?_⟩
  · intro i
    show (f i).getLeft? = none ∨ (f i).getLeft? = some (u i) ∨ (f i).getLeft? = some (v i)
    have := hft i
    simp only [t, mem_insert, mem_map, mem_univ, true_and, Function.Embedding.inr_apply] at this
    rcases this with h1 | h1 | ⟨c, h1⟩
    · right; left; rw [h1]; rfl
    · right; right; rw [h1]; rfl
    · left; rw [← h1]; rfl
  · intro i j hi hij
    simp only at hi hij
    apply hfinj
    cases hfi : f i with
    | inl b =>
      cases hfj : f j with
      | inl b' =>
        rw [hfi, hfj] at hij
        simp only [Sum.getLeft?_inl, Option.some.injEq] at hij
        rw [hij]
      | inr c =>
        rw [hfi, hfj] at hij
        simp at hij
    | inr c =>
      rw [hfi] at hi
      simp at hi
  · have hsub : (univ.filter fun i => (f i).getLeft? = none).image f ⊆
        univ.map Function.Embedding.inr := by
      intro x hx
      simp only [mem_image, mem_filter, mem_univ, true_and] at hx
      obtain ⟨i, hi, rfl⟩ := hx
      simp only [mem_map, mem_univ, true_and, Function.Embedding.inr_apply]
      cases hfi : f i with
      | inl b => rw [hfi] at hi; simp at hi
      | inr c => exact ⟨c, rfl⟩
    have := Finset.card_le_card hsub
    rw [Finset.card_image_of_injective _ hfinj, card_map, card_univ, Fintype.card_fin] at this
    convert this using 2
lemma exists_box_of_not_valid {n m s : ℕ} (u v : Fin n → Fin m) (h : ¬ ValidCuckoo u v s) :
    ∃ k ∈ Icc 1 n, ∃ K ∈ powersetCard k (univ : Finset (Fin m)),
      ∃ T ∈ powersetCard (k + s + 1) (univ : Finset (Fin n)), ∀ i ∈ T, u i ∈ K ∧ v i ∈ K := by
  classical
  have : ¬ ∀ S : Finset (Fin n), S.card ≤ (S.image u ∪ S.image v).card + s :=
    fun hh => h (validCuckoo_of_hall u v hh)
  push Not at this
  obtain ⟨S, hS⟩ := this
  set K := S.image u ∪ S.image v with hKdef
  have hSne : S.Nonempty := by rw [← Finset.card_pos]; omega
  obtain ⟨i0, hi0⟩ := hSne
  have hK1 : 1 ≤ K.card :=
    Finset.card_pos.mpr ⟨u i0, mem_union_left _ (mem_image_of_mem u hi0)⟩
  have hSn : S.card ≤ n := by have := card_le_univ S; simpa using this
  obtain ⟨T, hTS, hT⟩ := Finset.exists_subset_card_eq (s := S) (n := K.card + s + 1) (by omega)
  refine ⟨K.card, mem_Icc.mpr ⟨hK1, by omega⟩, K, mem_powersetCard.mpr ⟨subset_univ _, rfl⟩, T,
    mem_powersetCard.mpr ⟨subset_univ _, hT⟩, fun i hi => ⟨?_, ?_⟩⟩
  · exact mem_union_left _ (mem_image_of_mem u (hTS hi))
  · exact mem_union_right _ (mem_image_of_mem v (hTS hi))
lemma uprob_eq {Ω : Type*} [Fintype Ω] (E : Ω → Prop) [DecidablePred E] :
    uprob E = ((univ.filter E).card : ℝ) / (Fintype.card Ω : ℝ) := by
  unfold uprob; congr
lemma uprob_bex_le {Ω ι : Type*} [Fintype Ω] (I : Finset ι) (E : ι → Ω → Prop) :
    uprob (fun ω => ∃ x ∈ I, E x ω) ≤ ∑ x ∈ I, uprob (E x) := by
  rw [← Finset.sum_coe_sort I]
  refine le_trans (uprob_mono fun ω h => ?_) (uprob_exists_le (fun (x : I) => E x.1))
  obtain ⟨x, hx, h⟩ := h
  exact ⟨⟨x, hx⟩, h⟩
lemma box_count {n m : ℕ} (hm : 0 < m) (T : Finset (Fin n)) (K : Finset (Fin m)) :
    ((univ.filter fun f : Fin n → Fin m => ∀ i ∈ T, f i ∈ K).card : ℝ) / (m : ℝ) ^ n
      = ((K.card : ℝ) / m) ^ T.card := by
  classical
  have h1 : (univ.filter fun f : Fin n → Fin m => ∀ i ∈ T, f i ∈ K) =
      Fintype.piFinset (fun i => if i ∈ T then K else univ) := by
    ext f
    simp only [mem_filter, mem_univ, true_and, Fintype.mem_piFinset]
    constructor
    · intro hf i
      split_ifs with hi
      · exact hf i hi
      · exact mem_univ _
    · intro hf i hi
      have := hf i
      rwa [if_pos hi] at this
  rw [h1, Fintype.card_piFinset]
  push_cast
  rw [← Fin.prod_const n (m : ℝ), ← Finset.prod_div_distrib]
  have h2 : ∀ i : Fin n, ((if i ∈ T then K else univ).card : ℝ) / m =
      if i ∈ T then (K.card : ℝ) / m else 1 := by
    intro i
    have hm' : (m : ℝ) ≠ 0 := by exact_mod_cast hm.ne'
    split_ifs
    · rfl
    · rw [card_univ, Fintype.card_fin, div_self hm']
  simp_rw [h2]
  rw [Finset.prod_ite_mem, Finset.prod_const, Finset.univ_inter]
lemma box_prob {n m : ℕ} (hm : 0 < m) (T : Finset (Fin n)) (K : Finset (Fin m)) :
    uprob (fun uv : (Fin n → Fin m) × (Fin n → Fin m) => ∀ i ∈ T, uv.1 i ∈ K ∧ uv.2 i ∈ K)
      = ((K.card : ℝ) / m) ^ (2 * T.card) := by
  classical
  rw [uprob_eq]
  have hP : (univ.filter fun uv : (Fin n → Fin m) × (Fin n → Fin m) =>
        ∀ i ∈ T, uv.1 i ∈ K ∧ uv.2 i ∈ K) =
      (univ.filter fun f : Fin n → Fin m => ∀ i ∈ T, f i ∈ K) ×ˢ
        (univ.filter fun f : Fin n → Fin m => ∀ i ∈ T, f i ∈ K) := by
    ext ⟨a, b⟩
    simp only [mem_filter, mem_univ, true_and, mem_product]
    constructor
    · intro h; exact ⟨fun i hi => (h i hi).1, fun i hi => (h i hi).2⟩
    · rintro ⟨h1, h2⟩ i hi; exact ⟨h1 i hi, h2 i hi⟩
  rw [hP, card_product, Fintype.card_prod, Fintype.card_fun, Fintype.card_fin, Fintype.card_fin]
  push_cast
  rw [mul_comm 2, pow_mul, ← box_count hm T K]
  ring
lemma q_le : Real.exp (5 / 2) / 16 ≤ 4 / 5 := by
  have h1 : Real.exp 1 < 2.7182818286 := Real.exp_one_lt_d9
  have h5 : Real.exp (5 / 2) ^ 2 = Real.exp 1 ^ 5 := by
    rw [← Real.exp_nat_mul, ← Real.exp_nat_mul]; norm_num
  have hpos := Real.exp_pos (5 / 2)
  have he0 := Real.exp_pos 1
  have : Real.exp 1 ^ 5 < 2.7182818286 ^ 5 := by gcongr
  nlinarith
lemma term_bound {n m s k : ℕ} (hn : 0 < n) (hm : 16 * n ≤ m) :
    (m.choose k : ℝ) * (n.choose (k + s + 1)) * ((k : ℝ) / m) ^ (2 * (k + s + 1))
      ≤ ((s + 1).factorial : ℝ) * 2 ^ (s + 1) / ((16 : ℝ) ^ (s + 1) * 16 ^ (s + 1) * (n : ℝ) ^ (s + 1))
          * (Real.exp (5 / 2) / 16) ^ k := by
  have hN : (0 : ℝ) < n := by exact_mod_cast hn
  have hM : 16 * (n : ℝ) ≤ m := by exact_mod_cast hm
  have hMpos : (0 : ℝ) < m := by linarith
  have hK0 : (0 : ℝ) ≤ k := Nat.cast_nonneg k
  have hA : (m.choose k : ℝ) ≤ (m : ℝ) ^ k / k.factorial := Nat.choose_le_pow_div k m
  have hB : (n.choose (k + s + 1) : ℝ) ≤ (n : ℝ) ^ (k + s + 1) / (k + s + 1).factorial :=
    Nat.choose_le_pow_div (k + s + 1) n
  have e1 : (k : ℝ) ^ k / k.factorial ≤ Real.exp k := Real.pow_div_factorial_le_exp (k : ℝ) hK0 k
  have e2 : (k : ℝ) ^ (k + s + 1) / (k + s + 1).factorial ≤ Real.exp k :=
    Real.pow_div_factorial_le_exp (k : ℝ) hK0 _
  have e3 : (k : ℝ) ^ (s + 1) ≤ (s + 1).factorial * 2 ^ (s + 1) * Real.exp ((k : ℝ) / 2) := by
    have := Real.pow_div_factorial_le_exp ((k : ℝ) / 2) (by positivity) (s + 1)
    rw [div_pow, div_div, div_le_iff₀ (by positivity)] at this
    linarith
  have hMpow : ((16 : ℝ) * n) ^ (k + 2 * (s + 1)) ≤ (m : ℝ) ^ (k + 2 * (s + 1)) :=
    pow_le_pow_left₀ (by positivity) hM _
  have hcm : (0 : ℝ) ≤ m.choose k := Nat.cast_nonneg _
  have hcn : (0 : ℝ) ≤ n.choose (k + s + 1) := Nat.cast_nonneg _
  calc (m.choose k : ℝ) * (n.choose (k + s + 1)) * ((k : ℝ) / m) ^ (2 * (k + s + 1))
      ≤ ((m : ℝ) ^ k / k.factorial) * ((n : ℝ) ^ (k + s + 1) / (k + s + 1).factorial)
          * ((k : ℝ) / m) ^ (2 * (k + s + 1)) := by gcongr
    _ = ((k : ℝ) ^ k / k.factorial) * ((k : ℝ) ^ (k + s + 1) / (k + s + 1).factorial)
          * (k : ℝ) ^ (s + 1) * ((n : ℝ) ^ (k + s + 1) / (m : ℝ) ^ (k + 2 * (s + 1))) := by
        rw [div_pow, show 2 * (k + s + 1) = k + (k + s + 1) + (s + 1) by ring]
        have : (m : ℝ) ^ (k + (k + s + 1) + (s + 1)) = (m : ℝ) ^ k * (m : ℝ) ^ (k + 2 * (s + 1)) := by
          rw [← pow_add]; congr 1; ring
        rw [this]
        field_simp
        ring
    _ ≤ Real.exp k * Real.exp k * ((s + 1).factorial * 2 ^ (s + 1) * Real.exp ((k : ℝ) / 2))
          * ((n : ℝ) ^ (k + s + 1) / ((16 : ℝ) * n) ^ (k + 2 * (s + 1))) := by
        gcongr
    _ = ((s + 1).factorial : ℝ) * 2 ^ (s + 1) / ((16 : ℝ) ^ (s + 1) * 16 ^ (s + 1) * (n : ℝ) ^ (s + 1))
          * (Real.exp (5 / 2) / 16) ^ k := by
        have hexp : Real.exp k * Real.exp k * Real.exp ((k : ℝ) / 2) = Real.exp (5 / 2) ^ k := by
          rw [← Real.exp_add, ← Real.exp_add, ← Real.exp_nat_mul]; congr 1; ring
        rw [div_pow, show (k + s + 1) = k + (s + 1) by ring]
        field_simp
        rw [← hexp]
        ring
lemma sum_bound {n m s : ℕ} (hn : 0 < n) (hm : 16 * n ≤ m) :
    ∑ k ∈ Icc 1 n, (m.choose k : ℝ) * (n.choose (k + s + 1)) * ((k : ℝ) / m) ^ (2 * (k + s + 1))
      ≤ 4 * ((s + 1).factorial : ℝ) / (32 * (n : ℝ)) ^ (s + 1) := by
  have hN : (0 : ℝ) < n := by exact_mod_cast hn
  set C := ((s + 1).factorial : ℝ) * 2 ^ (s + 1) /
    ((16 : ℝ) ^ (s + 1) * 16 ^ (s + 1) * (n : ℝ) ^ (s + 1)) with hC
  set q := Real.exp (5 / 2) / 16 with hq
  have hq0 : 0 ≤ q := by positivity
  have hq1 : q ≤ 4 / 5 := q_le
  have hC0 : 0 ≤ C := by positivity
  calc _ ≤ ∑ k ∈ Icc 1 n, C * q ^ k := Finset.sum_le_sum fun k _ => term_bound hn hm
    _ = C * ∑ k ∈ Ico 1 (n + 1), q ^ k := by rw [← Finset.mul_sum]; rfl
    _ ≤ C * (q ^ 1 / (1 - q)) :=
        mul_le_mul_of_nonneg_left (geom_sum_Ico_le_of_lt_one hq0 (by linarith)) hC0
    _ ≤ C * 4 := by
        apply mul_le_mul_of_nonneg_left _ hC0
        rw [pow_one, div_le_iff₀ (by linarith)]
        linarith
    _ ≤ 4 * ((s + 1).factorial : ℝ) / (32 * (n : ℝ)) ^ (s + 1) := by
        rw [hC, mul_pow, div_mul_eq_mul_div, div_le_div_iff₀ (by positivity) (by positivity)]
        have h64 : (2 : ℝ) ^ (s + 1) * 32 ^ (s + 1) ≤ 16 ^ (s + 1) * 16 ^ (s + 1) := by
          rw [← mul_pow, ← mul_pow]
          exact pow_le_pow_left₀ (by norm_num) (by norm_num) _
        have hf : (0 : ℝ) ≤ (s + 1).factorial := Nat.cast_nonneg _
        have hn' : (0 : ℝ) ≤ (n : ℝ) ^ (s + 1) := by positivity
        nlinarith [mul_le_mul_of_nonneg_left h64 (mul_nonneg hf hn')]
theorem cuckoo_real (n m s : ℕ) (hn : 0 < n) (hm : 16 * n ≤ m) :
    uprob (fun uv : (Fin n → Fin m) × (Fin n → Fin m) => ¬ ValidCuckoo uv.1 uv.2 s)
      ≤ 4 * ((s + 1).factorial : ℝ) / (32 * (n : ℝ)) ^ (s + 1) := by
  have hm0 : 0 < m := by omega
  refine le_trans ?_ (sum_bound (s := s) hn hm)
  refine le_trans (uprob_mono fun uv h => exists_box_of_not_valid uv.1 uv.2 h) ?_
  refine le_trans (uprob_bex_le _ _) (Finset.sum_le_sum fun k _ => ?_)
  refine le_trans (uprob_bex_le _ _) ?_
  have : ∀ K ∈ powersetCard k (univ : Finset (Fin m)),
      uprob (fun uv : (Fin n → Fin m) × (Fin n → Fin m) =>
        ∃ T ∈ powersetCard (k + s + 1) (univ : Finset (Fin n)), ∀ i ∈ T, uv.1 i ∈ K ∧ uv.2 i ∈ K)
      ≤ (n.choose (k + s + 1) : ℝ) * ((k : ℝ) / m) ^ (2 * (k + s + 1)) := by
    intro K hK
    rw [mem_powersetCard] at hK
    refine le_trans (uprob_bex_le _ _) ?_
    rw [Finset.sum_congr rfl fun T hT => box_prob hm0 T K]
    rw [Finset.sum_congr rfl fun T hT => by rw [(mem_powersetCard.mp hT).2, hK.2]]
    rw [Finset.sum_const, card_powersetCard, card_univ, Fintype.card_fin, nsmul_eq_mul]
  refine le_trans (Finset.sum_le_sum this) ?_
  rw [Finset.sum_const, card_powersetCard, card_univ, Fintype.card_fin, nsmul_eq_mul, mul_assoc]
end OptBinsSol
end
section
namespace OblivRAMLib
open OblivRAM OptBins
open OblivCircuit (uprob)
theorem uprob_equiv {α β : Type*} [Fintype α] [Fintype β] (e : α ≃ β) (P : β → Prop) :
    uprob (fun a => P (e a)) = uprob P := by
  classical
  unfold uprob
  rw [Fintype.card_congr e]
  congr 2
  exact Finset.card_bij (fun a _ => e a) (by simp) (by simp)
    (fun b hb => ⟨e.symm b, by simpa using hb, by simp⟩)
theorem uprob_fst {α β : Type*} [Fintype α] [Fintype β] [Nonempty β] (P : α → Prop) :
    uprob (fun x : α × β => P x.1) = uprob P := by
  classical
  unfold uprob
  have h1 : (Finset.univ.filter fun x : α × β => P x.1) =
      (Finset.univ.filter P) ×ˢ (Finset.univ : Finset β) := by ext x; simp
  rw [h1, Finset.card_product, Fintype.card_prod, Finset.card_univ]
  have : (0 : ℝ) < Fintype.card β := by exact_mod_cast Fintype.card_pos
  push_cast
  field_simp
theorem uprob_snd {α β : Type*} [Fintype α] [Fintype β] [Nonempty α] (P : β → Prop) :
    uprob (fun x : α × β => P x.2) = uprob P := by
  rw [← uprob_fst (β := α) P]
  exact uprob_equiv (Equiv.prodComm α β) (fun x : β × α => P x.1)
theorem uprob_mono {α : Type*} [Fintype α] {P Q : α → Prop} (h : ∀ a, P a → Q a) :
    uprob P ≤ uprob Q := by
  classical
  unfold uprob
  apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
  exact_mod_cast Finset.card_le_card (fun a ha => by simp at ha ⊢; exact h a ha)
theorem uniform_prob_eq {α : Type*} [Fintype α] [Nonempty α] (P : α → Prop) :
    ((PMF.uniformOfFintype α).toOuterMeasure {a | P a}).toReal = uprob P := by
  classical
  rw [PMF.toOuterMeasure_uniformOfFintype_apply]
  unfold uprob
  rw [ENNReal.toReal_div]
  simp only [ENNReal.toReal_natCast]
  congr 2
  rw [Fintype.card_subtype]
  rfl
theorem uprob_restrict {D X ι : Type*} [Fintype D] [DecidableEq D] [Fintype X] [Nonempty X]
    [Fintype ι] [DecidableEq ι] (p : ι → D) (hp : Function.Injective p) (P : (ι → X) → Prop) :
    uprob (fun O : D → X => P (fun i => O (p i))) = uprob P := by
  classical
  let q : D → Prop := fun d => d ∈ Finset.univ.image p
  let e : (D → X) ≃ ({d // q d} → X) × ({d // ¬ q d} → X) :=
    ((Equiv.sumCompl q).arrowCongr (Equiv.refl X)).symm.trans
      (Equiv.sumArrowEquivProdArrow _ _ _)
  let g : ι ≃ {d // q d} := Equiv.ofBijective (fun i => ⟨p i, Finset.mem_image_of_mem p
      (Finset.mem_univ i)⟩) ⟨fun a b h => hp (congrArg Subtype.val h), fun ⟨d, hd⟩ => by
        obtain ⟨i, -, hi⟩ := Finset.mem_image.mp hd
        exact ⟨i, Subtype.ext hi⟩⟩
  have key : ∀ O : D → X, (fun i => O (p i)) = fun i => (e O).1 (g i) := by
    intro O; funext i; rfl
  simp_rw [key]
  rw [uprob_equiv e (fun y => P (fun i => y.1 (g i)))]
  rw [uprob_fst (fun z : {d // q d} → X => P (fun i => z (g i)))]
  exact uprob_equiv ((g.symm).arrowCongr (Equiv.refl X)) P
def red (w j : ℕ) (x : Word w) : Fin (2 ^ j) := ⟨x.val % 2 ^ j, Nat.mod_lt _ (Nat.two_pow_pos j)⟩
theorem uprob_red {w j : ℕ} (hj : j ≤ w) {ι : Type*} [Fintype ι] [DecidableEq ι] (P : (ι → Fin (2 ^ j)) → Prop) :
    uprob (fun y : ι → Word w => P (fun i => red w j (y i))) = uprob P := by
  have hpow : 2 ^ (w - j) * 2 ^ j = 2 ^ w := by rw [← pow_add, Nat.sub_add_cancel hj]
  let c : Fin (2 ^ (w - j)) × Fin (2 ^ j) ≃ Word w := finProdFinEquiv.trans (finCongr hpow)
  have hc : ∀ x, red w j (c x) = x.2 := by
    rintro ⟨a, b⟩
    apply Fin.ext
    simp only [red, c, Equiv.trans_apply, finProdFinEquiv_apply_val, finCongr_apply, Fin.val_cast]
    rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt b.isLt]
  let e : (ι → Fin (2 ^ (w - j))) × (ι → Fin (2 ^ j)) ≃ (ι → Word w) :=
    (Equiv.arrowProdEquivProdArrow _ _ _).symm.trans (Equiv.arrowCongr (Equiv.refl ι) c)
  have he : ∀ z, (fun i => red w j (e z i)) = z.2 := by
    intro z; funext i; exact hc _
  rw [← uprob_equiv e]
  simp_rw [he]
  exact uprob_snd P
theorem validCuckoo_restrict {n k m s : ℕ} (u v : Fin (n + k) → Fin m)
    (h : ValidCuckoo u v s) :
    ValidCuckoo (fun i => u (Fin.castAdd k i)) (fun i => v (Fin.castAdd k i)) s := by
  classical
  obtain ⟨a, h1, h2, h3⟩ := h
  refine ⟨fun i => a (Fin.castAdd k i), fun i => h1 _, fun i j hi hij => ?_, ?_⟩
  · exact Fin.castAdd_injective _ _ (h2 _ _ hi hij)
  · refine le_trans ?_ h3
    refine Finset.card_le_card_of_injOn (Fin.castAdd k) (fun i hi => by simpa using hi) ?_
    intro i _ j _ hij; exact Fin.castAdd_injective _ _ hij
theorem cuckoo_fail_le (n k m s : ℕ) (hn : 0 < n + k) (hm : 16 * (n + k) ≤ m) :
    uprob (fun uv : (Fin n → Fin m) × (Fin n → Fin m) => ¬ ValidCuckoo uv.1 uv.2 s)
      ≤ 4 * ((s + 1).factorial : ℝ) / (32 * ((n + k : ℕ) : ℝ)) ^ (s + 1) := by
  have hm0 : 0 < m := by omega
  have : NeZero m := ⟨by omega⟩
  let e : (Fin (n + k) → Fin m) ≃ (Fin n → Fin m) × (Fin k → Fin m) :=
    (finSumFinEquiv.arrowCongr (Equiv.refl (Fin m))).symm.trans
      (Equiv.sumArrowEquivProdArrow _ _ _)
  let E2 : (Fin (n + k) → Fin m) × (Fin (n + k) → Fin m) ≃
      ((Fin n → Fin m) × (Fin n → Fin m)) × ((Fin k → Fin m) × (Fin k → Fin m)) :=
    (e.prodCongr e).trans (Equiv.prodProdProdComm _ _ _ _)
  have hE : ∀ y, (E2 y).1 = ((fun i => y.1 (Fin.castAdd k i)), (fun i => y.2 (Fin.castAdd k i))) := by
    intro y; rfl
  rw [← uprob_fst (β := (Fin k → Fin m) × (Fin k → Fin m))
    (fun uv : (Fin n → Fin m) × (Fin n → Fin m) => ¬ ValidCuckoo uv.1 uv.2 s)]
  rw [← uprob_equiv E2]
  refine le_trans (uprob_mono (Q := fun y : (Fin (n + k) → Fin m) × (Fin (n + k) → Fin m) =>
    ¬ ValidCuckoo y.1 y.2 s) ?_) (OptBinsSol.cuckoo_real (n + k) m s hn hm)
  intro y hy hv
  rw [hE] at hy
  exact hy (validCuckoo_restrict _ _ hv)
theorem oracle_cuckoo_fail_le {w j n k s : ℕ} (hj : j ≤ w) (hn : 0 < n + k)
    (hm : 16 * (n + k) ≤ 2 ^ j) (p0 p1 : Fin n → (Fin 3 → Word w))
    (hp : Function.Injective (Sum.elim p0 p1)) :
    uprob (fun O : Oracle w => ¬ ValidCuckoo (fun i => red w j (O (p0 i)))
        (fun i => red w j (O (p1 i))) s)
      ≤ 4 * ((s + 1).factorial : ℝ) / (32 * ((n + k : ℕ) : ℝ)) ^ (s + 1) := by
  classical
  have h1 := uprob_restrict (X := Word w) (Sum.elim p0 p1) hp
    (fun y => ¬ ValidCuckoo (fun i => red w j (y (Sum.inl i))) (fun i => red w j (y (Sum.inr i))) s)
  simp only [Sum.elim_inl, Sum.elim_inr] at h1
  rw [h1]
  have h2 := uprob_red (ι := Fin n ⊕ Fin n) hj
    (fun y => ¬ ValidCuckoo (fun i => y (Sum.inl i)) (fun i => y (Sum.inr i)) s)
  simp only at h2
  rw [h2]
  rw [← uprob_equiv (Equiv.sumArrowEquivProdArrow (Fin n) (Fin n) (Fin (2 ^ j))).symm] at *
  exact le_trans (le_of_eq (by rfl)) (cuckoo_fail_le n k (2 ^ j) s hn hm)
theorem outer_le_one {β : Type*} (p : PMF β) (s : Set β) : p.toOuterMeasure s ≤ 1 := by
  calc p.toOuterMeasure s ≤ p.toOuterMeasure Set.univ := (p.toOuterMeasure).mono (Set.subset_univ _)
    _ = 1 := by rw [PMF.toOuterMeasure_apply]; simp [PMF.tsum_coe]
theorem close_bind_of_eq_off {α β : Type*} [Fintype α] (μ : PMF α) (F H : α → PMF β)
    (B : Set α) (h : ∀ a, a ∉ B → F a = H a) :
    Close (μ.bind F) (μ.bind H) (μ.toOuterMeasure B).toReal := by
  classical
  intro E
  rw [PMF.toOuterMeasure_bind_apply, PMF.toOuterMeasure_bind_apply, tsum_fintype, tsum_fintype,
    PMF.toOuterMeasure_apply, tsum_fintype]
  have hfin : ∀ (G : α → PMF β) (a : α), μ a * (G a).toOuterMeasure E ≠ ⊤ := fun G a =>
    ENNReal.mul_ne_top (PMF.apply_ne_top μ a) (ne_top_of_le_ne_top ENNReal.one_ne_top
      (outer_le_one _ _))
  rw [ENNReal.toReal_sum (fun a _ => hfin F a), ENNReal.toReal_sum (fun a _ => hfin H a),
    ENNReal.toReal_sum (fun a _ => by
      unfold Set.indicator; split_ifs
      · exact PMF.apply_ne_top μ a
      · exact ENNReal.zero_ne_top)]
  rw [← Finset.sum_sub_distrib]
  refine le_trans (Finset.abs_sum_le_sum_abs _ _) (Finset.sum_le_sum fun a _ => ?_)
  by_cases ha : a ∈ B
  · rw [Set.indicator_of_mem ha, ENNReal.toReal_mul, ENNReal.toReal_mul, ← mul_sub, abs_mul,
      abs_of_nonneg ENNReal.toReal_nonneg]
    refine mul_le_of_le_one_right ENNReal.toReal_nonneg ?_
    have hx : ((F a).toOuterMeasure E).toReal ≤ 1 := ENNReal.toReal_le_of_le_ofReal zero_le_one
      (by simpa using outer_le_one _ _)
    have hy : ((H a).toOuterMeasure E).toReal ≤ 1 := ENNReal.toReal_le_of_le_ofReal zero_le_one
      (by simpa using outer_le_one _ _)
    rw [abs_le]; constructor <;> linarith [ENNReal.toReal_nonneg (a := (F a).toOuterMeasure E),
      ENNReal.toReal_nonneg (a := (H a).toOuterMeasure E)]
  · rw [Set.indicator_of_notMem ha, h a ha]; simp
end OblivRAMLib
end
section
namespace OblivRAMLib.TwoChoice
open OblivRAM OblivHT OblivRAMLib.ScanHT
open OblivCircuit (uprob)
variable {w n K : ℕ}
def hp0 (k : Word w) : Fin 3 → Word w := ![k, Word.zero w, Word.zero w]
def hp1 (k : Word w) : Fin 3 → Word w := ![k, Word.ofNat w 1, Word.zero w]
def hsh (j : ℕ) (O : Oracle w) (k : Word w) : Fin (2 ^ j) × Fin (2 ^ j) :=
  (red w j (O (hp0 k)), red w j (O (hp1 k)))
structure Spec (M : Machine w K) (fuel j : ℕ)
    (Rep : Oracle w → (Fin n → Elem w) → Regs w K → Mem w → Prop)
    (Good : Oracle w → (Fin n → Elem w) → Prop) (tb te : Trace)
    (LT : Fin (2 ^ j) × Fin (2 ^ j) → Trace) : Prop where
  build : ∀ (O : Oracle w) (I : Fin n → Elem w) (π : Equiv.Perm (Fin n)), DistinctKeys I →
    Good O I → ∃ r m, M.run O fuel (setIn (fun _ => Word.zero w) buildCmd) (loadArr (I ∘ π)) =
      PMF.pure (some (r, m, tb)) ∧ Rep O (I ∘ π) r m
  lookup : ∀ (O : Oracle w) X r m (k : Word w), Rep O X r m → ∃ r' m',
    M.run O fuel (setIn r (lookupCmd (some k))) m = PMF.pure (some (r', m', LT (hsh j O k))) ∧
      answer r' = idealAnswer X (some k) ∧ Rep O (unvisited X [some k]) r' m'
  lookupNone : ∀ (O : Oracle w) X r m, Rep O X r m →
    ∃ f : Fin (2 ^ j) × Fin (2 ^ j) → Regs w K × Mem w,
      M.run O fuel (setIn r (lookupCmd none)) m =
        (PMF.uniformOfFintype _).map (fun b => some ((f b).1, (f b).2, LT b)) ∧
      ∀ b, answer (f b).1 = none ∧ Rep O X (f b).1 (f b).2
  extract : ∀ (O : Oracle w) X r m, Rep O X r m → ∃ r' m',
    M.run O fuel (setIn r extractCmd) m = PMF.pure (some (r', m', te)) ∧ readArr n m' = X
theorem unvisited_comp_snoc (I : Fin n → Elem w) (Q : List (Option (Word w)))
    (π : Equiv.Perm (Fin n)) (q : Option (Word w)) :
    unvisited (unvisited I Q ∘ π) [q] = unvisited I (Q ++ [q]) ∘ π := by
  funext i
  apply Option.ext
  rintro ⟨k, v⟩
  simp only [Option.mem_def, Function.comp, unvisited_some, List.mem_append, not_or]
  tauto
theorem idealAnswer_unv (I : Fin n → Elem w) (hI : DistinctKeys I) (Q : List (Option (Word w)))
    (π : Equiv.Perm (Fin n)) (k : Word w) (hk : some k ∉ Q) :
    idealAnswer (unvisited I Q ∘ π) (some k) = idealAnswer I (some k) := by
  classical
  have hiff : (∃ i v, (unvisited I Q ∘ π) i = some (k, v)) ↔ ∃ i v, I i = some (k, v) := by
    constructor
    · rintro ⟨i, v, hi⟩
      simp only [Function.comp, unvisited_some] at hi
      exact ⟨π i, v, hi.1⟩
    · rintro ⟨i, v, hi⟩
      refine ⟨π.symm i, v, ?_⟩
      simp only [Function.comp, Equiv.apply_symm_apply, unvisited_some]
      exact ⟨hi, hk⟩
  simp only [idealAnswer]
  by_cases h : ∃ i v, I i = some (k, v)
  · rw [dif_pos (hiff.mpr h), dif_pos h]
    have h1 := (unvisited_some I Q _ _ _).mp
      (Classical.choose_spec (Classical.choose_spec (hiff.mpr h)))
    have h2 := Classical.choose_spec (Classical.choose_spec h)
    have he := hI _ _ _ _ _ h1.1 h2
    have e4 := h1.1.symm.trans ((congrArg I he).trans h2)
    simp only [Option.some.injEq, Prod.mk.injEq, true_and] at e4
    rw [e4]
  · rw [dif_neg (fun h' => h (hiff.mp h')), dif_neg h]
section hybrid
variable (M : Machine w K) (fuel j : ℕ) (tb te : Trace) (LT : Fin (2 ^ j) × Fin (2 ^ j) → Trace)
  (a : OblivHT.Adversary w n)
noncomputable def nx (h : LHist w) (x : Fin (2 ^ j) × Fin (2 ^ j)) : LHist w :=
  h ++ [(idealAnswer a.input (a.next h), LT x)]
noncomputable def kont (O : Oracle w) : Option (Regs w K × Mem w × LHist w) →
    PMF (Option (Outcome w n))
  | none => PMF.pure none
  | some (r2, m2, h) => (M.run O fuel (setIn r2 extractCmd) m2).map fun
      | none => none
      | some (_, m3, te) => some (tb, h, readArr n m3, te)
variable {M fuel j tb te LT a}
variable {Rep : Oracle w → (Fin n → Elem w) → Regs w K → Mem w → Prop}
  {Good : Oracle w → (Fin n → Elem w) → Prop}
end hybrid
noncomputable def seqS (X : Type*) [Fintype X] [Nonempty X] : ℕ → PMF (List X)
  | 0 => PMF.pure []
  | T + 1 => (PMF.uniformOfFintype X).bind fun x => (seqS X T).map (x :: ·)
theorem seqS_length {X : Type*} [Fintype X] [Nonempty X] :
    ∀ T, ∀ l ∈ (seqS X T).support, l.length = T := by
  intro T
  induction T with
  | zero => intro l hl; simp [seqS] at hl; simp [hl]
  | succ T ih =>
    intro l hl
    simp only [seqS, PMF.mem_support_bind_iff, PMF.support_map, Set.mem_image] at hl
    obtain ⟨x, -, l', hl', rfl⟩ := hl
    simp [ih l' hl']
theorem bind_congr_support {α β : Type*} (p : PMF α) (f g : α → PMF β)
    (h : ∀ a ∈ p.support, f a = g a) : p.bind f = p.bind g := by
  ext b
  simp only [PMF.bind_apply]
  refine tsum_congr fun a => ?_
  by_cases ha : a ∈ p.support
  · rw [h a ha]
  · rw [(PMF.apply_eq_zero_iff p a).mpr ha]; simp
section ideal
variable {j : ℕ} (te : Trace) (LT : Fin (2 ^ j) × Fin (2 ^ j) → Trace) (a : OblivHT.Adversary w n)
theorem idealP_eq : ∀ T (h : LHist w),
    OblivRAMLib.idealP (nx j LT a) T h = (seqS _ T).map (fun l =>
      idealLookups a (fun i => (l.map LT ++ [te]).getD (i - h.length - 1) []) T h) := by
  intro T
  induction T with
  | zero => intro h; simp [OblivRAMLib.idealP, seqS, idealLookups, PMF.pure_map]
  | succ T ih =>
    intro h
    simp only [OblivRAMLib.idealP, seqS, PMF.map_bind, PMF.map_comp]
    refine congrArg (PMF.bind _) (funext fun x => ?_)
    rw [ih]
    refine congrArg (fun f => PMF.map f _) (funext fun l => ?_)
    simp only [Function.comp, idealLookups]
    have e1 : (List.map LT (x :: l) ++ [te]).getD (h.length + 1 - h.length - 1) [] = LT x := by
      simp
    rw [e1]
    apply idealLookups_congr
    intro i hi _
    simp only [nx, List.length_append, List.length_singleton] at hi ⊢
    have : i - h.length - 1 = (i - (h.length + 1) - 1) + 1 := by omega
    rw [this, List.map_cons, List.cons_append, List.getD_cons_succ]
end ideal
theorem hsh_uniform {j : ℕ} (hw : 1 ≤ w) (hj : j ≤ w) :
    (PMF.uniformOfFintype (Oracle w)).map (hsh j) =
      PMF.uniformOfFintype (Word w → Fin (2 ^ j) × Fin (2 ^ j)) := by
  classical
  apply close_zero_eq
  intro E
  rw [PMF.toOuterMeasure_map_apply]
  have h1 := uniform_prob_eq (α := Oracle w) (fun O => hsh j O ∈ E)
  have h2 := uniform_prob_eq (α := Word w → Fin (2 ^ j) × Fin (2 ^ j)) (fun F => F ∈ E)
  simp only [Set.ofPred_mem_eq] at h2
  have h1' : ((PMF.uniformOfFintype (Oracle w)).toOuterMeasure (hsh j ⁻¹' E)).toReal =
      uprob (fun O => hsh j O ∈ E) := h1
  rw [h1', h2]
  have hz : Word.zero w ≠ Word.ofNat w 1 := by
    intro h
    have := congrArg Fin.val h
    simp only [Word.zero, Word.ofNat] at this
    rw [Nat.mod_eq_of_lt (Nat.one_lt_two_pow (by omega))] at this
    exact absurd this (by norm_num)
  have hinj : Function.Injective (Sum.elim hp0 hp1 : Word w ⊕ Word w → (Fin 3 → Word w)) := by
    rintro (x | x) (y | y) hxy
    · have := congrFun hxy 0; simp [hp0] at this; rw [this]
    · have := congrFun hxy 1; simp [hp0, hp1] at this; exact absurd this hz
    · have := congrFun hxy 1; simp [hp0, hp1] at this; exact absurd this.symm hz
    · have := congrFun hxy 0; simp [hp1] at this; rw [this]
  have k1 := uprob_restrict (X := Word w) _ hinj
    (fun y => (fun k => (red w j (y (Sum.inl k)), red w j (y (Sum.inr k)))) ∈ E)
  have k2 := uprob_red (ι := Word w ⊕ Word w) hj
    (fun z => (fun k => (z (Sum.inl k), z (Sum.inr k))) ∈ E)
  let e : (Word w ⊕ Word w → Fin (2 ^ j)) ≃ (Word w → Fin (2 ^ j) × Fin (2 ^ j)) :=
    (Equiv.sumArrowEquivProdArrow _ _ _).trans (Equiv.arrowProdEquivProdArrow _ _ _).symm
  have k3 := uprob_equiv e (fun F => F ∈ E)
  have : uprob (fun O => hsh j O ∈ E) = uprob (fun F : Word w → Fin (2 ^ j) × Fin (2 ^ j) => F ∈ E) := by
    rw [← k3]
    exact k1.trans k2
  rw [this]; simp
variable {M : Machine w K} {fuel j : ℕ} {tb te : Trace} {LT : Fin (2 ^ j) × Fin (2 ^ j) → Trace}
  {Rep : Oracle w → (Fin n → Elem w) → Regs w K → Mem w → Prop}
  {Good : Oracle w → (Fin n → Elem w) → Prop}
noncomputable def Sim (tb te : Trace) (LT : Fin (2 ^ j) × Fin (2 ^ j) → Trace) (T : ℕ) :
    PMF (List Trace) :=
  (seqS _ T).map fun l => tb :: (l.map LT ++ [te])
end OblivRAMLib.TwoChoice
end
section
set_option autoImplicit false
namespace OblivRAMLib2.SecXComb
def spreadL {α : Type*} : List Bool → List α → List (Option α)
  | [], _ => []
  | true :: bs, x :: xs => some x :: spreadL bs xs
  | true :: bs, [] => none :: spreadL bs []
  | false :: bs, xs => none :: spreadL bs xs
variable {α : Type*}
theorem spreadL_length : ∀ (bs : List Bool) (xs : List α), (spreadL bs xs).length = bs.length
  | [], _ => rfl
  | true :: bs, _ :: xs => by simp [spreadL, spreadL_length bs xs]
  | true :: bs, [] => by simp [spreadL, spreadL_length bs []]
  | false :: bs, xs => by simp [spreadL, spreadL_length bs xs]
theorem spreadL_isSome : ∀ (bs : List Bool) (xs : List α), xs.length = bs.count true →
    (spreadL bs xs).map Option.isSome = bs
  | [], _, _ => rfl
  | true :: bs, _ :: xs, h => by
    simp only [spreadL, List.map_cons, Option.isSome_some]
    rw [spreadL_isSome bs xs (by simp [List.count_cons] at h; omega)]
  | true :: bs, [], h => by simp [List.count_cons] at h
  | false :: bs, xs, h => by
    simp only [spreadL, List.map_cons, Option.isSome_none]
    rw [spreadL_isSome bs xs (by simpa [List.count_cons] using h)]
theorem spreadL_filterMap : ∀ (bs : List Bool) (xs : List α), xs.length = bs.count true →
    (spreadL bs xs).filterMap id = xs
  | [], xs, h => by simp at h; simp [spreadL, h]
  | true :: bs, x :: xs, h => by
    have := spreadL_filterMap bs xs (by simp [List.count_cons] at h; omega)
    simpa [spreadL] using this
  | true :: bs, [], h => by simp [List.count_cons] at h
  | false :: bs, xs, h => by
    have := spreadL_filterMap bs xs (by simpa [List.count_cons] using h)
    simpa [spreadL] using this
theorem spreadL_recon : ∀ (L : List (Option α)), spreadL (L.map Option.isSome) (L.filterMap id) = L
  | [] => rfl
  | none :: L => by have := spreadL_recon L; simpa [spreadL] using this
  | some x :: L => by have := spreadL_recon L; simpa [spreadL] using this
theorem spreadL_mem : ∀ (bs : List Bool) (xs : List α) (p : ℕ) (y : α),
    (spreadL bs xs).getD p none = some y → y ∈ xs
  | [], _, p, y, h => by simp [spreadL] at h
  | true :: bs, x :: xs, p, y, h => by
    cases p with
    | zero => simp [spreadL] at h; simp [h]
    | succ p => simp only [spreadL, List.getD_cons_succ] at h; exact List.mem_cons_of_mem _ (spreadL_mem bs xs p y h)
  | true :: bs, [], p, y, h => by
    cases p with
    | zero => simp [spreadL] at h
    | succ p => simp only [spreadL, List.getD_cons_succ] at h; exact spreadL_mem bs [] p y h
  | false :: bs, xs, p, y, h => by
    cases p with
    | zero => simp [spreadL] at h
    | succ p => simp only [spreadL, List.getD_cons_succ] at h; exact spreadL_mem bs xs p y h
theorem spreadL_inj : ∀ (bs : List Bool) (xs : List α), xs.Nodup → ∀ (p q : ℕ) (y : α),
    (spreadL bs xs).getD p none = some y → (spreadL bs xs).getD q none = some y → p = q
  | [], _, _, p, q, y, h, _ => by simp [spreadL] at h
  | true :: bs, x :: xs, hn, p, q, y, hp, hq => by
    have hn' := List.nodup_cons.mp hn
    cases p with
    | zero =>
      cases q with
      | zero => rfl
      | succ q =>
        simp only [spreadL, List.getD_cons_zero, List.getD_cons_succ, Option.some.injEq] at hp hq
        subst hp; exact absurd (spreadL_mem bs xs q x hq) hn'.1
    | succ p =>
      cases q with
      | zero =>
        simp only [spreadL, List.getD_cons_zero, List.getD_cons_succ, Option.some.injEq] at hp hq
        subst hq; exact absurd (spreadL_mem bs xs p x hp) hn'.1
      | succ q =>
        simp only [spreadL, List.getD_cons_succ] at hp hq
        rw [spreadL_inj bs xs hn'.2 p q y hp hq]
  | true :: bs, [], hn, p, q, y, hp, hq => by
    cases p with
    | zero => simp [spreadL] at hp
    | succ p =>
      cases q with
      | zero => simp [spreadL] at hq
      | succ q =>
        simp only [spreadL, List.getD_cons_succ] at hp hq
        rw [spreadL_inj bs [] hn p q y hp hq]
  | false :: bs, xs, hn, p, q, y, hp, hq => by
    cases p with
    | zero => simp [spreadL] at hp
    | succ p =>
      cases q with
      | zero => simp [spreadL] at hq
      | succ q =>
        simp only [spreadL, List.getD_cons_succ] at hp hq
        rw [spreadL_inj bs xs hn p q y hp hq]
def toFunL {m : ℕ} (L : List (Option α)) : Fin m → Option α := fun q => L.getD q none
theorem toFunL_ofFn {m : ℕ} (A : Fin m → Option α) : toFunL (List.ofFn A) = A := by
  funext q; simp [toFunL]
theorem ofFn_toFunL {m : ℕ} (L : List (Option α)) (h : L.length = m) :
    List.ofFn (toFunL (m := m) L) = L := by
  apply List.ext_getElem (by simp [h])
  intro i h1 h2
  simp [toFunL, List.getElem?_eq_getElem h2]
variable {n : ℕ}
def InjP {m : ℕ} (St : Finset (Fin n)) (A : Fin m → Option (Fin n)) : Prop :=
  (∀ p q i, A p = some i → A q = some i → p = q) ∧ (∀ p i, A p = some i → i ∈ St) ∧
    (∀ i ∈ St, ∃ p, A p = some i)
noncomputable def e0 (St : Finset (Fin n)) (j : Fin St.card) : Fin n := St.orderEmbOfFin rfl j
theorem e0_mem (St : Finset (Fin n)) (j : Fin St.card) : e0 St j ∈ St :=
  St.orderEmbOfFin_mem rfl j
theorem e0_inj (St : Finset (Fin n)) : Function.Injective (e0 St) :=
  (St.orderEmbOfFin rfl).injective
theorem e0_surj (St : Finset (Fin n)) (i : Fin n) (hi : i ∈ St) : ∃ j, e0 St j = i := by
  refine ⟨(St.orderIsoOfFin rfl).symm ⟨i, hi⟩, ?_⟩
  have := St.coe_orderIsoOfFin_apply rfl ((St.orderIsoOfFin rfl).symm ⟨i, hi⟩)
  simp only [OrderIso.apply_symm_apply] at this
  simp only [e0]; rw [← this]
noncomputable def ell (St : Finset (Fin n)) (γ : Equiv.Perm (Fin St.card)) : List (Fin n) :=
  List.ofFn fun j => e0 St (γ j)
theorem ell_inj (St : Finset (Fin n)) : Function.Injective (ell St) := by
  intro γ γ' h
  have := List.ofFn_injective h
  ext j
  have := congrFun this j
  exact congrArg Fin.val (e0_inj St this)
theorem ell_nodup (St : Finset (Fin n)) (γ : Equiv.Perm (Fin St.card)) : (ell St γ).Nodup := by
  unfold ell
  rw [List.nodup_ofFn]
  exact (e0_inj St).comp γ.injective
theorem ell_length (St : Finset (Fin n)) (γ : Equiv.Perm (Fin St.card)) :
    (ell St γ).length = St.card := by simp [ell]
theorem mem_ell (St : Finset (Fin n)) (γ : Equiv.Perm (Fin St.card)) (x : Fin n) :
    x ∈ ell St γ ↔ x ∈ St := by
  simp only [ell, List.mem_ofFn]
  constructor
  · rintro ⟨j, rfl⟩; exact e0_mem St _
  · intro hx
    obtain ⟨j, hj⟩ := e0_surj St x hx
    exact ⟨γ.symm j, by simp [hj]⟩
theorem enum_exists (St : Finset (Fin n)) (l : List (Fin n)) (hnd : l.Nodup)
    (hlen : l.length = St.card) (hmem : ∀ x, x ∈ l ↔ x ∈ St) :
    ∃ γ : Equiv.Perm (Fin St.card), l = ell St γ := by
  classical
  let g : Fin St.card → Fin n := fun j => l.get ⟨j, by omega⟩
  have hg : ∀ j, g j ∈ St := fun j => (hmem _).mp (List.get_mem _ _)
  let k : Fin St.card → Fin St.card := fun j => Classical.choose (e0_surj St (g j) (hg j))
  have hk : ∀ j, e0 St (k j) = g j := fun j => Classical.choose_spec (e0_surj St (g j) (hg j))
  have kinj : Function.Injective k := by
    intro a b h
    have e : g a = g b := by rw [← hk a, ← hk b, h]
    have := (List.Nodup.get_inj_iff hnd).mp e
    exact Fin.ext (by simpa using congrArg Fin.val this)
  refine ⟨Equiv.ofBijective k (Finite.injective_iff_bijective.mp kinj), ?_⟩
  apply List.ext_getElem (by simp [ell, hlen])
  intro i h1 h2
  simp only [ell, List.getElem_ofFn, Equiv.ofBijective_apply]
  rw [hk]; rfl
noncomputable def realL (m : ℕ) (St : Finset (Fin n)) : PMF (Fin m → Option (Fin n)) :=
  (seqSub m St.card).bind fun bits =>
    (PMF.uniformOfFintype (Equiv.Perm (Fin St.card))).map fun γ =>
      toFunL (spreadL bits (ell St γ))
noncomputable def canon (m : ℕ) (St : Finset (Fin n)) : Fin m → Option (Fin n) := fun q =>
  if h : q.val < St.card then some (e0 St ⟨q, h⟩) else none
noncomputable def idealL (m : ℕ) (St : Finset (Fin n)) : PMF (Fin m → Option (Fin n)) :=
  (PMF.uniformOfFintype (Equiv.Perm (Fin m))).map fun σ : Equiv.Perm (Fin m) => canon m St ∘ ⇑σ
theorem injP_spread {m : ℕ} (St : Finset (Fin n)) (bits : List Bool) (hb : VL m St.card bits)
    (γ : Equiv.Perm (Fin St.card)) : InjP St (toFunL (m := m) (spreadL bits (ell St γ))) := by
  have hc : (ell St γ).length = bits.count true := by rw [ell_length, hb.2]
  refine ⟨fun p q i hp hq => Fin.ext (spreadL_inj bits _ (ell_nodup St γ) p q i hp hq),
    fun p i hp => (mem_ell St γ i).mp (spreadL_mem bits _ p i hp), fun i hi => ?_⟩
  have hi' : i ∈ (spreadL bits (ell St γ)).filterMap id := by
    rw [spreadL_filterMap bits _ hc]; exact (mem_ell St γ i).mpr hi
  rw [List.mem_filterMap] at hi'
  obtain ⟨o, ho, hoi⟩ := hi'
  simp only [id] at hoi; subst hoi
  obtain ⟨p, hp, hpe⟩ := List.getElem_of_mem ho
  have hpm : p < m := by rw [spreadL_length, hb.1] at hp; exact hp
  refine ⟨⟨p, hpm⟩, ?_⟩
  simp only [toFunL]
  rw [List.getD_eq_getElem _ _ hp, hpe]
theorem filterMap_ofFn_eq {m : ℕ} (A : Fin m → Option (Fin n)) :
    (List.ofFn A).filterMap id = (List.finRange m).filterMap A := by
  rw [List.ofFn_eq_map, List.filterMap_map]; rfl
theorem injP_list {m : ℕ} (St : Finset (Fin n)) (A : Fin m → Option (Fin n)) (hA : InjP St A) :
    ((List.ofFn A).filterMap id).Nodup ∧ ((List.ofFn A).filterMap id).length = St.card ∧
      ∀ x, x ∈ (List.ofFn A).filterMap id ↔ x ∈ St := by
  classical
  rw [filterMap_ofFn_eq]
  have hnd : ((List.finRange m).filterMap A).Nodup :=
    (List.nodup_finRange m).filterMap (fun a a' b ha ha' => hA.1 a a' b ha ha')
  have hmem : ∀ x, x ∈ (List.finRange m).filterMap A ↔ x ∈ St := by
    intro x
    simp only [List.mem_filterMap, List.mem_finRange, true_and]
    exact ⟨fun ⟨p, hp⟩ => hA.2.1 p x hp, fun hx => hA.2.2 x hx⟩
  refine ⟨hnd, ?_, hmem⟩
  rw [← List.toFinset_card_of_nodup hnd]
  congr 1; ext x; simp [hmem x]
theorem count_isSome {m : ℕ} (A : Fin m → Option (Fin n)) :
    ((List.ofFn A).map Option.isSome).count true = ((List.ofFn A).filterMap id).length := by
  induction (List.ofFn A) with
  | nil => rfl
  | cons o L ih =>
    cases o with
    | none => simp [ih]
    | some x => simp [List.count_cons, ih]
open Classical in
theorem realL_apply {m : ℕ} (St : Finset (Fin n)) (hm : St.card ≤ m) (A : Fin m → Option (Fin n)) :
    realL m St A = if InjP St A then ((m.choose St.card : ENNReal))⁻¹ *
      ((St.card.factorial : ENNReal))⁻¹ else 0 := by
  classical
  unfold realL
  rw [PMF.bind_apply]
  split_ifs with hA
  · set L := List.ofFn A
    set bA := L.map Option.isSome
    obtain ⟨hnd, hlen, hmem⟩ := injP_list St A hA
    have hvA : VL m St.card bA := ⟨by simp [bA, L], by rw [count_isSome, hlen]⟩
    have hF : ∀ (bits : List Bool), VL m St.card bits → Function.Injective
        (fun γ : Equiv.Perm (Fin St.card) => toFunL (m := m) (spreadL bits (ell St γ))) := by
      intro bits hb γ γ' h
      have h1 := congrArg List.ofFn h
      simp only at h1
      rw [ofFn_toFunL _ (by rw [spreadL_length, hb.1]),
        ofFn_toFunL _ (by rw [spreadL_length, hb.1])] at h1
      have h2 := congrArg (List.filterMap id) h1
      rw [spreadL_filterMap _ _ (by rw [ell_length, hb.2]),
        spreadL_filterMap _ _ (by rw [ell_length, hb.2])] at h2
      exact ell_inj St h2
    rw [tsum_eq_single bA]
    · rw [seqSub_apply m _ hm, if_pos hvA]
      congr 1
      obtain ⟨γ0, hγ0⟩ := enum_exists St _ hnd hlen hmem
      have e : toFunL (m := m) (spreadL bA (ell St γ0)) = A := by
        rw [← hγ0, spreadL_recon, toFunL_ofFn]
      rw [← e, uniform_map_inj_apply _ (hF bA hvA), Fintype.card_perm, Fintype.card_fin]
    · intro bits hne
      by_cases hb : VL m St.card bits
      · rw [map_apply_not_range _ _ _ ?_, mul_zero]
        intro γ he
        apply hne
        have h1 := congrArg List.ofFn he
        rw [ofFn_toFunL _ (by rw [spreadL_length, hb.1])] at h1
        show bits = (List.ofFn A).map Option.isSome
        rw [← h1, spreadL_isSome _ _ (by rw [ell_length, hb.2])]
      · rw [seqSub_apply m _ hm, if_neg hb, zero_mul]
  · refine ENNReal.tsum_eq_zero.mpr fun bits => ?_
    by_cases hb : VL m St.card bits
    · rw [map_apply_not_range _ _ _ ?_, mul_zero]
      intro γ he
      exact hA (he ▸ injP_spread St bits hb γ)
    · rw [seqSub_apply m _ hm, if_neg hb, zero_mul]
theorem injP_canon {m : ℕ} (St : Finset (Fin n)) (hm : St.card ≤ m) : InjP St (canon m St) := by
  refine ⟨fun p q i hp hq => ?_, fun p i hp => ?_, fun i hi => ?_⟩
  · unfold canon at hp hq
    split_ifs at hp hq with h1 h2
    simp only [Option.some.injEq] at hp hq
    have := e0_inj St (hp.trans hq.symm)
    exact Fin.ext (by simpa using congrArg Fin.val this)
  · unfold canon at hp; split_ifs at hp with h1
    simp only [Option.some.injEq] at hp; rw [← hp]; exact e0_mem St _
  · obtain ⟨j, hj⟩ := e0_surj St i hi
    refine ⟨⟨j, by omega⟩, ?_⟩
    simp only [canon, j.2, dif_pos]; rw [← hj]
theorem injP_comp {m : ℕ} (St : Finset (Fin n)) (A : Fin m → Option (Fin n)) (hA : InjP St A)
    (σ : Equiv.Perm (Fin m)) : InjP St (A ∘ σ) := by
  refine ⟨fun p q i hp hq => σ.injective (hA.1 _ _ i hp hq), fun p i hp => hA.2.1 _ i hp,
    fun i hi => ?_⟩
  obtain ⟨p, hp⟩ := hA.2.2 i hi
  exact ⟨σ.symm p, by simp [hp]⟩
theorem card_some {m : ℕ} (St : Finset (Fin n)) (A : Fin m → Option (Fin n)) (hA : InjP St A) :
    Fintype.card {q // A q ≠ none} = St.card := by
  classical
  have hs : ∀ q : {q // A q ≠ none}, ∃ i, A q = some i := fun q => Option.ne_none_iff_exists'.mp q.2
  let f : {q // A q ≠ none} → St := fun q => ⟨Classical.choose (hs q),
    hA.2.1 q _ (Classical.choose_spec (hs q))⟩
  have hf : Function.Bijective f := by
    constructor
    · intro a b h
      have h' : Classical.choose (hs a) = Classical.choose (hs b) := congrArg Subtype.val h
      apply Subtype.ext
      apply hA.1 a b (Classical.choose (hs a)) (Classical.choose_spec (hs a))
      rw [h']; exact Classical.choose_spec (hs b)
    · intro ⟨i, hi⟩
      obtain ⟨p, hp⟩ := hA.2.2 i hi
      have hpn : A p ≠ none := by simp [hp]
      refine ⟨⟨p, hpn⟩, Subtype.ext ?_⟩
      have e : some i = some (Classical.choose (hs ⟨p, hpn⟩)) :=
        hp.symm.trans (Classical.choose_spec (hs ⟨p, hpn⟩))
      exact (Option.some.inj e).symm
  rw [Fintype.card_of_bijective hf]; simp
theorem trans_inj {m : ℕ} (St : Finset (Fin n)) (A A' : Fin m → Option (Fin n))
    (hA : InjP St A) (hA' : InjP St A') : ∃ τ : Equiv.Perm (Fin m), ∀ q, A (τ q) = A' q := by
  classical
  have hs : ∀ q : {q // A' q ≠ none}, ∃ i, A' q = some i := fun q =>
    Option.ne_none_iff_exists'.mp q.2
  have hp : ∀ q : {q // A' q ≠ none}, ∃ p, A p = A' q := by
    intro q
    obtain ⟨i, hi⟩ := hs q
    obtain ⟨p, hp⟩ := hA.2.2 i (hA'.2.1 q i hi)
    exact ⟨p, hp.trans hi.symm⟩
  let φ : {q // A' q ≠ none} → {p // A p ≠ none} := fun q =>
    ⟨Classical.choose (hp q), by rw [Classical.choose_spec (hp q)]; exact q.2⟩
  have hφ : ∀ q, A (φ q) = A' q := fun q => Classical.choose_spec (hp q)
  have bij : Function.Bijective φ := by
    constructor
    · intro a b h
      have e : A' a = A' b := by rw [← hφ a, ← hφ b, h]
      obtain ⟨i, hi⟩ := hs a
      exact Subtype.ext (hA'.1 a b i hi (e ▸ hi))
    · intro ⟨p, hpn⟩
      obtain ⟨i, hi⟩ := Option.ne_none_iff_exists'.mp hpn
      obtain ⟨q, hq⟩ := hA'.2.2 i (hA.2.1 p i hi)
      refine ⟨⟨q, by simp [hq]⟩, Subtype.ext ?_⟩
      exact hA.1 _ _ i ((hφ ⟨q, _⟩).trans hq) hi
  have hc : Fintype.card {q // ¬ (A' q ≠ none)} = Fintype.card {p // ¬ (A p ≠ none)} := by
    have c1 := Fintype.card_subtype_compl (fun q => A' q ≠ none)
    have c2 := Fintype.card_subtype_compl (fun q => A q ≠ none)
    rw [card_some St A hA] at c2; rw [card_some St A' hA'] at c1
    rw [c1, c2]
  let e2 := Fintype.equivOfCardEq hc
  let τf : Fin m → Fin m := fun q =>
    if h : A' q ≠ none then (φ ⟨q, h⟩).1 else (e2 ⟨q, h⟩).1
  have hτ : ∀ q, A (τf q) = A' q := by
    intro q
    by_cases h : A' q ≠ none
    · simp only [τf, dif_pos h]; exact hφ ⟨q, h⟩
    · simp only [τf, dif_neg h]
      have := (e2 ⟨q, h⟩).2
      push Not at h this
      rw [h, this]
  have inj : Function.Injective τf := by
    intro a b hab
    by_cases ha : A' a ≠ none
    · by_cases hb : A' b ≠ none
      · simp only [τf, dif_pos ha, dif_pos hb] at hab
        exact congrArg Subtype.val (bij.1 (Subtype.ext hab))
      · exfalso; have e1 := hτ a; have e2 := hτ b; rw [hab] at e1
        push Not at hb; rw [e1, hb] at e2; exact ha e2
    · by_cases hb : A' b ≠ none
      · exfalso; have e1 := hτ a; have e2 := hτ b; rw [hab] at e1
        push Not at ha; rw [e1, ha] at e2; exact hb e2.symm
      · simp only [τf, dif_neg ha, dif_neg hb] at hab
        exact congrArg Subtype.val ((e2.injective) (Subtype.ext hab))
  exact ⟨Equiv.ofBijective τf (Finite.injective_iff_bijective.mp inj), hτ⟩
theorem idealL_comp {m : ℕ} (St : Finset (Fin n)) (A : Fin m → Option (Fin n))
    (τ : Equiv.Perm (Fin m)) : idealL m St (A ∘ τ) = idealL m St A := by
  have e : idealL m St = (idealL m St).map (fun B => B ∘ τ) := by
    unfold idealL
    rw [PMF.map_comp]
    have := OblivRAMLib.uniform_map_equiv (Equiv.mulRight τ)
    conv_lhs => rw [← this]
    rw [PMF.map_comp]
    rfl
  rw [e, map_apply_inj _ (fun B : Fin m → Option (Fin n) => B ∘ τ) ?_ A]
  · rw [← e]
  · intro B B' h
    funext q
    have := congrFun h (τ.symm q)
    simpa using this
theorem realL_eq_idealL {m : ℕ} (St : Finset (Fin n)) (hm : St.card ≤ m) :
    realL m St = idealL m St := by
  classical
  apply pmf_eq_of_const (InjP St)
  · intro a b ha hb; rw [realL_apply St hm, realL_apply St hm, if_pos ha, if_pos hb]
  · intro a ha; rw [realL_apply St hm, if_neg ha]
  · intro a b ha hb
    obtain ⟨τ, hτ⟩ := trans_inj St a b ha hb
    have : b = a ∘ τ := funext fun q => (hτ q).symm
    rw [this, idealL_comp]
  · intro a ha
    unfold idealL
    exact map_apply_not_range _ _ _ (fun σ he => ha (by rw [← he]; exact injP_comp St _ (injP_canon St hm) σ))
end OblivRAMLib2.SecXComb
end
section
set_option autoImplicit false
namespace OblivRAMLib2.SecXComb
variable {n : ℕ}
def lidx (π : Equiv.Perm (Fin n)) (St : Finset (Fin n)) : List (Fin n) :=
  ((List.finRange n).filter fun p => decide (π p ∈ St)).map π
noncomputable def relab (St : Finset (Fin n)) (γ : Equiv.Perm (Fin St.card)) : Equiv.Perm (Fin n) :=
  γ.extendDomain (St.orderIsoOfFin rfl).toEquiv
end OblivRAMLib2.SecXComb
end
section
set_option autoImplicit false
namespace OblivRAMLib2.SecXCond
open OblivRAMLib
variable {D X Ans Tr : Type*} [Fintype D] [DecidableEq D] [Fintype X] [Nonempty X]
def cond (q : List (Ans × Tr) → Option D) (LT : X → Tr) (O : D → X) (h h0 : List (Ans × Tr)) :
    Prop :=
  ∀ i d, h.length ≤ i → q (h0.take i) = some d → ∀ e ∈ h0[i]?, LT (O d) = e.2
variable (q : List (Ans × Tr) → Option D) (A : List (Ans × Tr) → Ans) (LT : X → Tr)
def nxA (h : List (Ans × Tr)) (x : X) : List (Ans × Tr) := h ++ [(A h, LT x)]
theorem realP_prefix (O : D → X) : ∀ T (h h0 : List (Ans × Tr)),
    realP q (nxA A LT) O T h h0 ≠ 0 → h0.take h.length = h ∧ h0.length = h.length + T := by
  intro T
  induction T with
  | zero =>
    intro h h0 hne
    simp only [realP, PMF.pure_apply, ne_eq, ite_eq_right_iff, Classical.not_imp] at hne
    obtain ⟨rfl, -⟩ := hne
    simp
  | succ T ih =>
    intro h h0 hne
    simp only [realP] at hne
    have key : ∀ x, realP q (nxA A LT) O T (nxA A LT h x) h0 ≠ 0 →
        h0.take h.length = h ∧ h0.length = h.length + (T + 1) := by
      intro x hx
      obtain ⟨h1, h2⟩ := ih _ _ hx
      simp only [nxA, List.length_append, List.length_singleton] at h1 h2
      refine ⟨?_, by omega⟩
      have := congrArg (List.take h.length) h1
      rw [List.take_take, min_eq_left (by omega), List.take_left' rfl] at this
      exact this
    cases hq : q h with
    | some d => rw [hq] at hne; exact key _ hne
    | none =>
      rw [hq] at hne
      simp only [PMF.bind_apply, ne_eq, ENNReal.tsum_eq_zero, not_forall, mul_eq_zero,
        not_or] at hne
      obtain ⟨x, -, hx⟩ := hne
      exact key x hx
theorem cond_step (O : D → X) (h h0 : List (Ans × Tr)) (x : X)
    (hpre : h0.take (h.length + 1) = nxA A LT h x) :
    cond q LT O h h0 ↔ ((∀ d, q h = some d → LT (O d) = LT x) ∧
      cond q LT O (nxA A LT h x) h0) := by
  have hlen1 : (nxA A LT h x).length = h.length + 1 := by simp [nxA]
  have hh : h0.take h.length = h := by
    have := congrArg (List.take h.length) hpre
    rw [List.take_take, min_eq_left (by omega)] at this
    rw [this]; simp [nxA]
  have he : h0[h.length]? = some (A h, LT x) := by
    have h1 : (h0.take (h.length + 1))[h.length]? = some (A h, LT x) := by
      rw [hpre]; simp [nxA]
    rw [List.getElem?_take] at h1
    simpa using h1
  constructor
  · intro hc
    refine ⟨fun d hd => ?_, fun i d hi hqi e he' => hc i d (by rw [hlen1] at hi; omega) hqi e he'⟩
    have := hc h.length d le_rfl (by rw [hh]; exact hd) (A h, LT x) (by rw [he]; rfl)
    exact this
  · rintro ⟨h1, h2⟩ i d hi hqi e he'
    by_cases hie : i = h.length
    · subst hie
      rw [he] at he'
      simp only [Option.mem_def, Option.some.injEq] at he'
      subst he'
      rw [hh] at hqi
      exact h1 d hqi
    · exact h2 i d (by rw [hlen1]; omega) hqi e he'
open Classical in
theorem realP_factor : ∀ T (h h0 : List (Ans × Tr)), ∃ c : ENNReal, ∀ O : D → X,
    realP q (nxA A LT) O T h h0 = if cond q LT O h h0 then c else 0 := by
  intro T
  induction T with
  | zero =>
    intro h h0
    refine ⟨if h0 = h then 1 else 0, fun O => ?_⟩
    simp only [realP, PMF.pure_apply]
    by_cases e : h0 = h
    · subst e
      have : cond q LT O h0 h0 := by
        intro i d hi _ e he
        rw [List.getElem?_eq_none (by omega)] at he; simp at he
      simp [this]
    · simp [e]
  | succ T ih =>
    intro h h0
    by_cases hx : ∃ x, h0.take (h.length + 1) = nxA A LT h x
    · obtain ⟨x0, hx0⟩ := hx
      obtain ⟨c1, hc1⟩ := ih (nxA A LT h x0) h0
      have hval : ∀ (O : D → X) (x : X), realP q (nxA A LT) O T (nxA A LT h x) h0 =
          if nxA A LT h x = nxA A LT h x0 then (if cond q LT O (nxA A LT h x0) h0 then c1 else 0)
          else 0 := by
        intro O x
        split_ifs with e1 e2
        · rw [e1, hc1, if_pos e2]
        · rw [e1, hc1, if_neg e2]
        · by_contra hne
          obtain ⟨p1, -⟩ := realP_prefix q A LT O T _ _ hne
          apply e1
          have l1 : (nxA A LT h x).length = h.length + 1 := by simp [nxA]
          rw [l1] at p1; rw [← p1, hx0]
      cases hq : q h with
      | some d =>
        refine ⟨c1, fun O => ?_⟩
        simp only [realP, hq]
        rw [hval O (O d), cond_step q A LT O h h0 x0 hx0]
        by_cases e : nxA A LT h (O d) = nxA A LT h x0
        · have eLT : LT (O d) = LT x0 := by
            simpa [nxA] using e
          rw [if_pos e]
          have h' : ∀ d', q h = some d' → LT (O d') = LT x0 := by
            intro d' hd'; rw [hq] at hd'; cases hd'; exact eLT
          by_cases hc : cond q LT O (nxA A LT h x0) h0
          · rw [if_pos hc, if_pos ⟨h', hc⟩]
          · rw [if_neg hc, if_neg (fun x => hc x.2)]
        · have : ¬ LT (O d) = LT x0 := fun h' => e (by simp [nxA, h'])
          rw [if_neg e, if_neg (fun hc => this (hc.1 d hq))]
      | none =>
        refine ⟨∑' x, (PMF.uniformOfFintype X) x *
          (if nxA A LT h x = nxA A LT h x0 then c1 else 0), fun O => ?_⟩
        simp only [realP, hq, PMF.bind_apply]
        rw [cond_step q A LT O h h0 x0 hx0]
        simp only [hq, reduceCtorEq, false_imp_iff, implies_true, true_and]
        simp only [hval O]
        by_cases hc : cond q LT O (nxA A LT h x0) h0
        · simp only [hc, if_true]
        · simp [hc]
    · refine ⟨0, fun O => ?_⟩
      have z : realP q (nxA A LT) O (T + 1) h h0 = 0 := by
        by_contra hne
        obtain ⟨p1, p2⟩ := realP_prefix q A LT O (T + 1) h h0 hne
        apply hx
        have hlt : h.length < h0.length := by omega
        refine ⟨Classical.choice ⟨Classical.arbitrary X⟩, ?_⟩
        simp only [realP] at hne
        have key : ∀ x, realP q (nxA A LT) O T (nxA A LT h x) h0 ≠ 0 →
            h0.take (h.length + 1) = nxA A LT h x := by
          intro x hx'
          obtain ⟨q1, -⟩ := realP_prefix q A LT O T _ _ hx'
          have l1 : (nxA A LT h x).length = h.length + 1 := by simp [nxA]
          rwa [l1] at q1
        exfalso
        cases hq : q h with
        | some d => rw [hq] at hne; exact hx ⟨_, key _ hne⟩
        | none =>
          rw [hq] at hne
          simp only [PMF.bind_apply, ne_eq, ENNReal.tsum_eq_zero, not_forall, mul_eq_zero,
            not_or] at hne
          obtain ⟨x, -, hx'⟩ := hne
          exact hx ⟨x, key x hx'⟩
      rw [z]; simp
variable {Ω F : Type*} [Fintype Ω] [Nonempty Ω]
open Classical in
noncomputable def kappa (H : Ω → D → X) (g : Ω → F) (f0 : F) (h0 : List (Ans × Tr)) : PMF F :=
  if hE : (Finset.univ.filter fun ω => cond q LT (H ω) [] h0).Nonempty then
    (PMF.uniformOfFinset _ hE).map g
  else PMF.pure f0
open Classical in
theorem disint (H : Ω → D → X) (g : Ω → F) (f0 : F) (T : ℕ) :
    (PMF.uniformOfFintype Ω).bind (fun ω => (realP q (nxA A LT) (H ω) T []).map (fun h => (h, g ω))) =
      ((PMF.uniformOfFintype Ω).bind (fun ω => realP q (nxA A LT) (H ω) T [])).bind
        (fun h => (kappa q LT H g f0 h).map (fun f => (h, f))) := by
  ext ⟨h0, y⟩
  obtain ⟨c, hc⟩ := realP_factor q A LT T [] h0
  set E := Finset.univ.filter fun ω => cond q LT (H ω) [] h0 with hE
  have pair : ∀ (p : PMF (List (Ans × Tr))) (z : F),
      (p.map (fun h => (h, z))) (h0, y) = if z = y then p h0 else 0 := by
    intro p z
    split_ifs with e
    · subst e; exact OblivRAMLib2.SecXComb.map_apply_inj p _ (fun a b h => (Prod.mk.inj h).1) h0
    · rw [PMF.map_apply]
      refine ENNReal.tsum_eq_zero.mpr fun h => ?_
      simp only [Prod.mk.injEq]
      split_ifs with hh
      · exact absurd hh.2.symm e
      · rfl
  have pair2 : ∀ (p : PMF F) (h : List (Ans × Tr)),
      (p.map (fun f => (h, f))) (h0, y) = if h = h0 then p y else 0 := by
    intro p h
    split_ifs with e
    · subst e; exact OblivRAMLib2.SecXComb.map_apply_inj p _ (fun a b h => (Prod.mk.inj h).2) y
    · rw [PMF.map_apply]
      refine ENNReal.tsum_eq_zero.mpr fun f => ?_
      simp only [Prod.mk.injEq]
      split_ifs with hh
      · exact absurd hh.1.symm e
      · rfl
  rw [PMF.bind_apply, PMF.bind_apply]
  simp only [pair, pair2]
  rw [tsum_eq_single h0 (fun h hne => by rw [if_neg hne, mul_zero])]
  rw [if_pos rfl, PMF.bind_apply]
  simp only [hc, PMF.uniformOfFintype_apply, tsum_fintype]
  by_cases hne : E.Nonempty
  · have hk : kappa q LT H g f0 h0 = (PMF.uniformOfFinset E hne).map g := by
      unfold kappa; rw [dif_pos hne]
    rw [hk, PMF.map_apply, tsum_fintype]
    simp only [PMF.uniformOfFinset_apply]
    have l1 : ∑ ω : Ω, (Fintype.card Ω : ENNReal)⁻¹ *
        (if g ω = y then (if cond q LT (H ω) [] h0 then c else 0) else 0) =
        (Fintype.card Ω : ENNReal)⁻¹ * c * ((E.filter fun ω => g ω = y).card : ENNReal) := by
      rw [← Finset.mul_sum]
      rw [mul_assoc]; congr 1
      rw [Finset.card_eq_sum_ones, Nat.cast_sum, Finset.mul_sum]
      rw [Finset.sum_filter, hE, Finset.sum_filter]
      refine Finset.sum_congr rfl fun ω _ => ?_
      by_cases h1 : g ω = y <;> by_cases h2 : cond q LT (H ω) [] h0 <;> simp [h1, h2]
    have l2 : ∑ ω : Ω, (Fintype.card Ω : ENNReal)⁻¹ * (if cond q LT (H ω) [] h0 then c else 0) =
        (Fintype.card Ω : ENNReal)⁻¹ * c * (E.card : ENNReal) := by
      rw [← Finset.mul_sum, mul_assoc]; congr 1
      rw [Finset.card_eq_sum_ones, Nat.cast_sum, Finset.mul_sum, hE, Finset.sum_filter]
      refine Finset.sum_congr rfl fun ω _ => ?_
      by_cases h2 : cond q LT (H ω) [] h0 <;> simp [h2]
    have l3 : ∑ ω : Ω, (if y = g ω then (if ω ∈ E then (E.card : ENNReal)⁻¹ else 0) else 0) =
        ((E.filter fun ω => g ω = y).card : ENNReal) * (E.card : ENNReal)⁻¹ := by
      have e3 : ∀ ω, (if y = g ω then (if ω ∈ E then (E.card : ENNReal)⁻¹ else 0) else 0) =
          if ω ∈ E.filter (fun ω => g ω = y) then (E.card : ENNReal)⁻¹ else 0 := by
        intro ω
        by_cases h1 : g ω = y
        · simp [h1, Finset.mem_filter]
        · simp [h1, Ne.symm h1, Finset.mem_filter]
      rw [Finset.sum_congr rfl (fun ω _ => e3 ω), Finset.sum_ite_mem, Finset.univ_inter,
        Finset.sum_const, nsmul_eq_mul]
    rw [l1, l2, l3]
    have hEc : (E.card : ENNReal) ≠ 0 := by exact_mod_cast hne.card_pos.ne'
    have hEt : (E.card : ENNReal) ≠ ⊤ := ENNReal.natCast_ne_top _
    calc (Fintype.card Ω : ENNReal)⁻¹ * c * ((E.filter fun ω => g ω = y).card : ENNReal)
        = (Fintype.card Ω : ENNReal)⁻¹ * c * ((E.filter fun ω => g ω = y).card : ENNReal) *
          ((E.card : ENNReal) * (E.card : ENNReal)⁻¹) := by
          rw [ENNReal.mul_inv_cancel hEc hEt, mul_one]
      _ = _ := by ring
  · have hE0 : ∀ ω, ¬ cond q LT (H ω) [] h0 := by
      intro ω hω; exact hne ⟨ω, by simp [hE, hω]⟩
    simp [hE0]
end OblivRAMLib2.SecXCond
end
section
set_option autoImplicit false
namespace OblivRAMLib2.SecX
open OblivRAM OblivHT OblivHT2 OblivRAMLib OblivRAMLib.TwoChoice OblivRAMLib2.SecXComb
open OblivRAMLib.ScanHT (unvisited_some queried_snoc unvisited_nil)
variable {w n K : ℕ}
def dropS (St : Finset (Fin n)) (I : Fin n → Elem w) : Fin n → Elem w :=
  fun i => if i ∈ St then none else I i
noncomputable def stashLaw (m₁ : ℕ) (I : Fin n → Elem w) (St : Finset (Fin n))
    (π : Equiv.Perm (Fin n)) : PMF (Fin m₁ → Elem w) :=
  (seqSub m₁ St.card).map fun bits => placeArr I (toFunL (spreadL bits (lidx π St)))
structure SpecX (M : Machine w K) (fuel j m₁ : ℕ) (H : Oracle w → Word w → Fin (2 ^ j) × Fin (2 ^ j))
    (Rep : Oracle w → (Fin n → Elem w) → Regs w K → Mem w → Prop)
    (Good : Oracle w → (Fin n → Elem w) → Prop) (St : Oracle w → (Fin n → Elem w) → Finset (Fin n))
    (tb te : Trace) (LT : Fin (2 ^ j) × Fin (2 ^ j) → Trace) : Prop where
  stash : ∀ (O : Oracle w) (I : Fin n → Elem w), DistinctKeys I → Good O I →
    (St O I).card ≤ m₁ ∧ ∀ i ∈ St O I, I i ≠ none
  build : ∀ (O : Oracle w) (I : Fin n → Elem w) (π : Equiv.Perm (Fin n)), DistinctKeys I →
    Good O I → ∃ μ : PMF (Regs w K × Mem w),
      M.run O fuel (setIn (fun _ => Word.zero w) buildCmd) (loadArr (I ∘ π)) =
        μ.map (fun x => some (x.1, x.2, tb)) ∧
      (∀ x ∈ μ.support, Rep O (dropS (St O I) I ∘ π) x.1 x.2) ∧
      μ.map (fun x => readArrAt (3 * n) m₁ x.2) = stashLaw m₁ I (St O I) π
  lookup : ∀ (O : Oracle w) X r m (k c : Word w), (c = Word.ofNat w 1 ∨ c = Word.ofNat w 2) →
    Rep O X r m → ∃ r' m',
    M.run O fuel (setIn r ![Word.ofNat w 1, k, c]) m = PMF.pure (some (r', m', LT (H O k))) ∧
      answer r' = idealAnswer X (some k) ∧ Rep O (unvisited X [some k]) r' m'
  lookupNone : ∀ (O : Oracle w) X r m, Rep O X r m →
    ∃ f : Fin (2 ^ j) × Fin (2 ^ j) → Regs w K × Mem w,
      M.run O fuel (setIn r (lookupCmd none)) m =
        (PMF.uniformOfFintype _).map (fun b => some ((f b).1, (f b).2, LT b)) ∧
      ∀ b, answer (f b).1 = none ∧ Rep O X (f b).1 (f b).2
  extract : ∀ (O : Oracle w) X r m, Rep O X r m → ∃ r' m',
    M.run O fuel (setIn r extractCmd) m = PMF.pure (some (r', m', te)) ∧ readArr n m' = X
theorem dropS_distinct (St : Finset (Fin n)) (I : Fin n → Elem w) (hI : DistinctKeys I) :
    DistinctKeys (dropS St I) := by
  intro i j k v v' hi hj
  unfold dropS at hi hj
  split_ifs at hi hj
  exact hI i j k v v' hi hj
def StashOK {m₁ : ℕ} (I : Fin n → Elem w) (St : Finset (Fin n)) (S₁ : Fin m₁ → Elem w) : Prop :=
  ∃ A : Fin m₁ → Option (Fin n), InjP St A ∧ S₁ = placeArr I A
theorem comb_some1 {m₁ : ℕ} (S₁ : Fin m₁ → Elem w) (S₂ : Fin 0 → Elem w) (k v : Word w)
    (x : Option (Word w)) (h : findKey S₁ k = some v) : combAnswer S₁ S₂ (some k) x = some v := by
  simp [combAnswer, h]
theorem comb_none12 {m₁ : ℕ} (S₁ : Fin m₁ → Elem w) (S₂ : Fin 0 → Elem w) (k : Word w)
    (x : Option (Word w)) (h1 : findKey S₁ k = none) (h2 : findKey S₂ k = none) :
    combAnswer S₁ S₂ (some k) x = x := by
  simp [combAnswer, h1, h2]
theorem findKey_none {m : ℕ} (S : Fin m → Elem w) (k : Word w) (h : ¬ ∃ i v, S i = some (k, v)) :
    findKey S k = none := by
  unfold findKey; rw [dif_neg h]
theorem findKey_some {m : ℕ} (S : Fin m → Elem w) (k : Word w) (h : ∃ i v, S i = some (k, v)) :
    ∃ i, S i = some (k, (findKey S k).getD k) ∧ (findKey S k).isSome := by
  unfold findKey; rw [dif_pos h]
  exact ⟨Classical.choose h, Classical.choose_spec (Classical.choose_spec h), rfl⟩
theorem idealAnswer_some (I : Fin n → Elem w) (k : Word w) (h : ∃ i v, I i = some (k, v)) :
    ∃ i, I i = some (k, (idealAnswer I (some k)).getD k) ∧ (idealAnswer I (some k)).isSome := by
  simp only [idealAnswer]; rw [dif_pos h]
  exact ⟨Classical.choose h, Classical.choose_spec (Classical.choose_spec h), rfl⟩
theorem idealAnswer_none (I : Fin n → Elem w) (k : Word w) (h : ¬ ∃ i v, I i = some (k, v)) :
    idealAnswer I (some k) = none := by
  simp only [idealAnswer]; rw [dif_neg h]
theorem comb_ok {m₁ : ℕ} (I : Fin n → Elem w) (hI : DistinctKeys I) (St : Finset (Fin n))
    (S₁ : Fin m₁ → Elem w) (hS : StashOK I St S₁) (S₂ : Fin 0 → Elem w) (k : Word w) :
    combAnswer S₁ S₂ (some k) (idealAnswer (dropS St I) (some k)) = idealAnswer I (some k) := by
  classical
  obtain ⟨A, hA, rfl⟩ := hS
  have h2 : findKey S₂ k = none := findKey_none S₂ k (fun ⟨i, _⟩ => i.elim0)
  have opt_eq : ∀ (o o' : Option (Word w)), o.isSome → o'.isSome → o.getD k = o'.getD k →
      o = o' := by
    intro o o' h1 h2 h3
    cases o <;> cases o' <;> simp_all
  by_cases h1 : ∃ q v, placeArr I A q = some (k, v)
  · obtain ⟨q, hq, hs⟩ := findKey_some _ k h1
    obtain ⟨v1, hv1⟩ := Option.isSome_iff_exists.mp hs
    rw [comb_some1 _ _ k v1 _ hv1]
    have hq' : placeArr I A q = some (k, v1) := by rw [hq, hv1]; rfl
    unfold placeArr at hq'
    cases hAq : A q with
    | none => rw [hAq] at hq'; simp at hq'
    | some i =>
      rw [hAq] at hq'
      simp only at hq'
      have hex : ∃ i v, I i = some (k, v) := ⟨i, v1, hq'⟩
      obtain ⟨i', hi', hs'⟩ := idealAnswer_some I k hex
      have := hI _ _ _ _ _ hq' hi'
      subst this
      rw [hq'] at hi'
      simp only [Option.some.injEq, Prod.mk.injEq, true_and] at hi'
      exact opt_eq _ _ rfl hs' (by simp [hi'])
  · rw [comb_none12 _ _ k _ (findKey_none _ k h1) h2]
    by_cases h3 : ∃ i v, I i = some (k, v)
    · obtain ⟨i, v, hi⟩ := h3
      have hiS : i ∉ St := by
        intro hiS
        obtain ⟨p, hp⟩ := hA.2.2 i hiS
        exact h1 ⟨p, v, by simp [placeArr, hp, hi]⟩
      have hd : dropS St I i = some (k, v) := by simp [dropS, hiS, hi]
      obtain ⟨i1, hi1, hs1⟩ := idealAnswer_some (dropS St I) k ⟨i, v, hd⟩
      obtain ⟨i2, hi2, hs2⟩ := idealAnswer_some I k ⟨i, v, hi⟩
      have e1 := (dropS_distinct St I hI) _ _ _ _ _ hi1 hd
      have e2 := hI _ _ _ _ _ hi2 hi
      subst e1; subst e2
      rw [hd] at hi1; rw [hi] at hi2
      simp only [Option.some.injEq, Prod.mk.injEq, true_and] at hi1 hi2
      exact opt_eq _ _ hs1 hs2 (by rw [← hi1, ← hi2])
    · rw [idealAnswer_none I k h3, idealAnswer_none]
      rintro ⟨i, v, hi⟩
      unfold dropS at hi; split_ifs at hi
      exact h3 ⟨i, v, hi⟩
section hybrid
variable (M : Machine w K) (fuel j m₁ : ℕ) (H : Oracle w → Word w → Fin (2 ^ j) × Fin (2 ^ j))
  (tb te : Trace) (LT : Fin (2 ^ j) × Fin (2 ^ j) → Trace) (a : OblivHT.Adversary w n)
variable {M fuel j m₁ H tb te LT a}
variable {Rep : Oracle w → (Fin n → Elem w) → Regs w K → Mem w → Prop}
  {Good : Oracle w → (Fin n → Elem w) → Prop} {St : Oracle w → (Fin n → Elem w) → Finset (Fin n)}
theorem lookupCmdX_some {m₁ : ℕ} (S₁ : Fin m₁ → Elem w) (S₂ : Fin 0 → Elem w)
    (k : Word w) : ∃ c : Word w, (c = Word.ofNat w 1 ∨ c = Word.ofNat w 2) ∧
      lookupCmdX S₁ S₂ (some k) = ![Word.ofNat w 1, k, c] := by
  have h2 : (findKey S₂ k).isSome = false := by
    unfold findKey; rw [dif_neg (by rintro ⟨i, -⟩; exact i.elim0)]; rfl
  simp only [lookupCmdX, h2]
  split_ifs
  · exact ⟨_, Or.inr rfl, rfl⟩
  · simp at *
  · exact ⟨_, Or.inl rfl, rfl⟩
end hybrid
end OblivRAMLib2.SecX
end
section
set_option autoImplicit false
namespace OblivRAMLib2.SecX
open OblivRAM OblivHT OblivHT2 OblivRAMLib OblivRAMLib.TwoChoice OblivRAMLib2.SecXComb
open OblivRAMLib.ScanHT (unvisited_some queried_snoc unvisited_nil idealLookups_congr)
variable {w n K : ℕ}
def condQ {j : ℕ} (LT : Fin (2 ^ j) × Fin (2 ^ j) → Trace) (Q : List (Option (Word w)))
    (O' : Word w → Fin (2 ^ j) × Fin (2 ^ j)) (h : LHist w) : Prop :=
  ∀ (i : ℕ) (d : Word w), Q[i]? = some (some d) → ∀ e : Option (Word w) × Trace, e ∈ h[i]? → LT (O' d) = e.2
theorem placed_canon {m₁ : ℕ} (S : Finset (Fin n)) (hS : S.card ≤ m₁) (i : Fin n) :
    Placed (canon m₁ S) i ↔ i ∈ S := by
  have h := injP_canon (m := m₁) S hS
  constructor
  · rintro ⟨p, hp⟩; exact h.2.1 p i hp
  · intro hi; exact h.2.2 i hi
theorem cond_iff {j : ℕ} (LT : Fin (2 ^ j) × Fin (2 ^ j) → Trace) (a : OblivHT.Adversary w n)
    (O' : Word w → Fin (2 ^ j) × Fin (2 ^ j)) (h : LHist w) :
    OblivRAMLib2.SecXCond.cond a.next LT O' [] h ↔ condQ LT (queried a h) O' h := by
  unfold OblivRAMLib2.SecXCond.cond condQ
  constructor
  · intro hc i d hq e he
    have hi : i < h.length := by
      by_contra hi; rw [List.getElem?_eq_none (by omega)] at he; simp at he
    have : (queried a h)[i]? = some (a.next (h.take i)) := by
      simp [queried, hi]
    rw [this] at hq
    exact hc i d (Nat.zero_le _) (Option.some.inj hq) e he
  · intro hc i d _ hq e he
    have hi : i < h.length := by
      by_contra hi; rw [List.getElem?_eq_none (by omega)] at he; simp at he
    exact hc i d (by simp [queried, hi, hq]) e he
theorem unv_dropS (S : Finset (Fin n)) (I : Fin n → Elem w) (Q : List (Option (Word w)))
    (i : Fin n) : unvisited (dropS S I) Q i = if i ∈ S then none else unvisited I Q i := by
  classical
  unfold unvisited dropS
  split_ifs <;> rfl
theorem fin0_eq {β : Type*} (f g : Fin 0 → β) : f = g := funext fun i => i.elim0
variable {M : Machine w K} {fuel j m₁ : ℕ} {H : Oracle w → Word w → Fin (2 ^ j) × Fin (2 ^ j)}
  {tb te : Trace} {LT : Fin (2 ^ j) × Fin (2 ^ j) → Trace}
  {Rep : Oracle w → (Fin n → Elem w) → Regs w K → Mem w → Prop}
  {Good : Oracle w → (Fin n → Elem w) → Prop} {St : Oracle w → (Fin n → Elem w) → Finset (Fin n)}
end OblivRAMLib2.SecX
end
section
set_option autoImplicit false
namespace SmallX
open OblivRAMLib2.SecXComb
variable {n : ℕ}
abbrev GU (U : Finset (Fin n)) := {γ : Equiv.Perm (Fin n) // ∀ i, i ∉ U → γ i = i}
instance instFlatX11 (U : Finset (Fin n)) : Nonempty (GU U) := ⟨⟨1, fun _ _ => rfl⟩⟩
def relab {m : ℕ} (γ : Equiv.Perm (Fin n)) (A : Fin m → Option (Fin n)) : Fin m → Option (Fin n) :=
  Option.map γ.symm ∘ A
def domL {m : ℕ} (A : Fin m → Option (Fin n)) : List Bool := List.ofFn fun p => (A p).isSome
theorem gu_mem {U : Finset (Fin n)} (γ : GU U) {i : Fin n} (hi : i ∈ U) : γ.1 i ∈ U := by
  by_contra h
  have e := γ.1.injective (γ.2 (γ.1 i) h)
  rw [e] at h; exact h hi
theorem gu_symm_mem {U : Finset (Fin n)} (γ : GU U) {i : Fin n} (hi : i ∈ U) : γ.1.symm i ∈ U := by
  by_contra h
  have := γ.2 _ h
  rw [Equiv.apply_symm_apply] at this
  exact h (this ▸ hi)
theorem injP_relab {m : ℕ} {U : Finset (Fin n)} (γ : GU U) (A : Fin m → Option (Fin n))
    (hA : InjP U A) : InjP U (relab γ.1 A) := by
  refine ⟨fun p q i hp hq => ?_, fun p i hp => ?_, fun i hi => ?_⟩
  · simp only [relab, Function.comp, Option.map_eq_some_iff] at hp hq
    obtain ⟨a, ha, rfl⟩ := hp
    obtain ⟨b, hb, hab⟩ := hq
    have : b = a := γ.1.symm.injective hab
    subst this
    exact hA.1 p q b ha hb
  · simp only [relab, Function.comp, Option.map_eq_some_iff] at hp
    obtain ⟨a, ha, rfl⟩ := hp
    exact gu_symm_mem γ (hA.2.1 p a ha)
  · obtain ⟨p, hp⟩ := hA.2.2 (γ.1 i) (gu_mem γ hi)
    exact ⟨p, by simp [relab, hp]⟩
theorem domL_relab {m : ℕ} (γ : Equiv.Perm (Fin n)) (A : Fin m → Option (Fin n)) :
    domL (relab γ A) = domL A := by
  unfold domL relab; congr 1; funext p; simp
theorem relab_inj {m : ℕ} {U : Finset (Fin n)} (A : Fin m → Option (Fin n)) (hA : InjP U A)
    (γ δ : GU U) (h : relab γ.1 A = relab δ.1 A) : γ = δ := by
  apply Subtype.ext
  apply Equiv.ext
  intro i
  by_cases hi : i ∈ U
  · obtain ⟨p, hp⟩ := hA.2.2 (γ.1 i) (gu_mem γ hi)
    have e := congrFun h p
    simp only [relab, Function.comp, hp, Option.map_some, Equiv.symm_apply_apply,
      Option.some.injEq] at e
    have := congrArg δ.1 e
    rw [Equiv.apply_symm_apply] at this
    exact this.symm
  · rw [γ.2 i hi, δ.2 i hi]
theorem relab_exists {m : ℕ} {U : Finset (Fin n)} (A B : Fin m → Option (Fin n))
    (hA : InjP U A) (hB : InjP U B) (hd : ∀ p, (A p).isSome = (B p).isSome) :
    ∃ γ : GU U, relab γ.1 A = B := by
  classical
  have hpos : ∀ i : Fin n, i ∈ U → ∃ q : Fin m × Fin n, A q.1 = some i ∧ B q.1 = some q.2 := by
    intro i hi
    obtain ⟨p, hp⟩ := hA.2.2 i hi
    have hs := hd p
    rw [hp, Option.isSome_some] at hs
    obtain ⟨j, hj⟩ := Option.isSome_iff_exists.mp hs.symm
    exact ⟨(p, j), hp, hj⟩
  let g : Fin n → Fin n := fun i => if h : i ∈ U then (Classical.choose (hpos i h)).2 else i
  have hg : ∀ i (h : i ∈ U), A (Classical.choose (hpos i h)).1 = some i ∧
      B (Classical.choose (hpos i h)).1 = some (g i) := by
    intro i h
    have := Classical.choose_spec (hpos i h)
    simp only [g, dif_pos h]; exact this
  have gU : ∀ i, i ∈ U → g i ∈ U := fun i h => hB.2.1 _ _ (hg i h).2
  have ginj : Function.Injective g := by
    intro i i' e
    by_cases hi : i ∈ U <;> by_cases hi' : i' ∈ U
    · have h1 := hg i hi
      have h2 := hg i' hi'
      have hp := hB.1 _ _ _ h1.2 (e ▸ h2.2)
      have := h1.1
      rw [hp, h2.1] at this
      exact (Option.some.inj this).symm
    · exfalso; have := gU i hi; rw [e] at this; simp only [g, dif_neg hi'] at this; exact hi' this
    · exfalso; have := gU i' hi'; rw [← e] at this; simp only [g, dif_neg hi] at this; exact hi this
    · simpa [g, dif_neg hi, dif_neg hi'] using e
  let eq := Equiv.ofBijective g (Finite.injective_iff_bijective.mp ginj)
  refine ⟨⟨eq.symm, fun i hi => ?_⟩, ?_⟩
  · apply eq.injective
    rw [Equiv.apply_symm_apply]
    show i = g i
    simp only [g, dif_neg hi]
  · funext p
    simp only [relab, Function.comp, Equiv.symm_symm]
    cases hAp : A p with
    | none =>
      have := hd p
      rw [hAp] at this
      simp only [Option.isSome_none] at this
      cases hBp : B p with
      | none => rfl
      | some j => rw [hBp] at this; simp at this
    | some i =>
      have hi : i ∈ U := hA.2.1 p i hAp
      have h1 := hg i hi
      have hpp := hA.1 _ _ _ h1.1 hAp
      rw [hpp] at h1
      simp only [Option.map_some]
      rw [h1.2]; rfl
theorem domL_VL {U : Finset (Fin n)} (A : Fin n → Option (Fin n)) (hA : InjP U A) :
    VL n U.card (domL A) := by
  refine ⟨by simp [domL], ?_⟩
  have h1 : domL A = (List.ofFn A).map Option.isSome := by
    unfold domL; rw [List.map_ofFn]; rfl
  rw [h1, count_isSome, (injP_list U A hA).2.1]
theorem domL_eq_iff {m : ℕ} (A B : Fin m → Option (Fin n)) :
    domL A = domL B ↔ ∀ p, (A p).isSome = (B p).isSome := by
  unfold domL
  rw [List.ofFn_inj]
  exact ⟨fun h p => congrFun h p, fun h => funext h⟩
theorem relab_law (U : Finset (Fin n)) (ι : List Bool → Fin n → Option (Fin n))
    (hι : ∀ bits, VL n U.card bits → InjP U (ι bits) ∧ domL (ι bits) = bits) :
    (seqSub n U.card).bind (fun bits =>
      (PMF.uniformOfFintype (GU U)).map (fun γ => relab γ.1 (ι bits))) = idealL n U := by
  classical
  have hU : U.card ≤ n := by simpa using Finset.card_le_univ U
  rw [← realL_eq_idealL U hU]
  set c0 : ENNReal := ((n.choose U.card : ENNReal))⁻¹ * ((Fintype.card (GU U) : ENNReal))⁻¹
  have hval : ∀ A, InjP U A → ((seqSub n U.card).bind (fun bits =>
      (PMF.uniformOfFintype (GU U)).map (fun γ => relab γ.1 (ι bits)))) A = c0 := by
    intro A hA
    have hd := domL_VL A hA
    rw [PMF.bind_apply, tsum_eq_single (domL A)]
    · rw [seqSub_apply n U.card hU, if_pos hd]
      obtain ⟨hI, hD⟩ := hι _ hd
      obtain ⟨γ0, hγ0⟩ := relab_exists (ι (domL A)) A hI hA (fun p => by
        have := (domL_eq_iff (ι (domL A)) A).mp hD p; exact this)
      have := uniform_map_inj_apply (fun γ : GU U => relab γ.1 (ι (domL A)))
        (fun γ δ h => relab_inj _ hI γ δ h) γ0
      simp only [hγ0] at this
      rw [this]
    · intro bits hb
      by_cases hv : VL n U.card bits
      · rw [map_apply_not_range _ _ _ (fun γ he => hb ?_), mul_zero]
        rw [← he, domL_relab, (hι bits hv).2]
      · rw [seqSub_apply n U.card hU, if_neg hv, zero_mul]
  apply pmf_eq_of_const (InjP U)
  · intro A B hA hB; rw [hval A hA, hval B hB]
  · intro A hA
    rw [PMF.bind_apply]
    refine ENNReal.tsum_eq_zero.mpr fun bits => ?_
    by_cases hv : VL n U.card bits
    · rw [map_apply_not_range _ _ _ (fun γ he => hA ?_), mul_zero]
      rw [← he]; exact injP_relab γ _ (hι bits hv).1
    · rw [seqSub_apply n U.card hU, if_neg hv, zero_mul]
  · intro A B hA hB; rw [realL_apply U hU, realL_apply U hU, if_pos hA, if_pos hB]
  · intro A hA; rw [realL_apply U hU, if_neg hA]
end SmallX
end
section
set_option autoImplicit false
namespace SmallX
open OblivRAM OblivHT OblivHT2 OblivRAMLib OblivRAMLib.TwoChoice OblivRAMLib2.SecX
  OblivRAMLib2.SecXComb
open OblivRAMLib.ScanHT (unvisited_some queried_snoc unvisited_nil)
variable {w n K : ℕ}
abbrev Bins (j : ℕ) := Fin (2 ^ j) × Fin (2 ^ j)
def hvec {j : ℕ} (F : Word w → Bins j) (I : Fin n → Elem w) : Fin n → Option (Bins j) :=
  fun i => (I i).map fun kv => F kv.1
noncomputable def placedSet {m : ℕ} (s : Fin m → Option (Fin n)) : Finset (Fin n) := by
  classical exact Finset.univ.filter (fun i => Placed s i)
theorem mem_placedSet {m : ℕ} (s : Fin m → Option (Fin n)) (i : Fin n) :
    i ∈ placedSet s ↔ Placed s i := by
  classical
  unfold placedSet; simp
def marks {L : ℕ} (ℓ : Fin L → Option (Fin n)) (X : Fin n → Elem w) : Fin L → Bool :=
  fun t => ((ℓ t).bind X).isSome
def cntM {L : ℕ} (mk : Fin L → Bool) : ℕ := (Finset.univ.filter fun t => mk t = true).card
def outArr {L : ℕ} (ℓ : Fin L → Option (Fin n)) (X : Fin n → Elem w)
    (θ : Fin n → Option (Fin L)) : Fin n → Elem w :=
  fun p => ((θ p).bind ℓ).bind X
def ThetaOK {L : ℕ} (θ : (Fin L → Bool) → List Bool → Fin n → Option (Fin L)) : Prop :=
  ∀ mk bits, VL n (cntM mk) bits →
    (∀ p q t, θ mk bits p = some t → θ mk bits q = some t → p = q) ∧
    (∀ p : Fin n, (θ mk bits p).isSome = bits.getD p false) ∧
    (∀ p t, θ mk bits p = some t → mk t = true) ∧
    (∀ t, mk t = true → ∃ p, θ mk bits p = some t)
def LayOK {L m₁ : ℕ} {β : Type*} (hv : Fin n → Option β) (ℓ : Fin L → Option (Fin n))
    (s : Fin m₁ → Option (Fin n)) : Prop :=
  (∀ t t' i, ℓ t = some i → ℓ t' = some i → t = t') ∧
  (∀ p q i, s p = some i → s q = some i → p = q) ∧
  (∀ t p i, ℓ t = some i → s p = some i → False) ∧
  (∀ i, (hv i).isSome ↔ ((∃ t, ℓ t = some i) ∨ (∃ p, s p = some i)))
structure SpecB (M : Machine w K) (fuel j m₁ L : ℕ) (H : Oracle w → Word w → Bins j)
    (Λ₁ : Type) [Fintype Λ₁] [Nonempty Λ₁] (act : Equiv.Perm (Fin n) → Equiv.Perm Λ₁)
    (lay : (Fin n → Option (Bins j)) → Λ₁ → Fin L → Option (Fin n))
    (stp : (Fin n → Option (Bins j)) → Λ₁ → Fin m₁ → Option (Fin n))
    (ν : PMF Trace) (θ : (Fin L → Bool) → List Bool → Fin n → Option (Fin L))
    (Rep : Oracle w → (Fin L → Option (Fin n)) → (Fin n → Elem w) → Regs w K → Mem w → Prop)
    (Good : Oracle w → (Fin n → Elem w) → Prop) (te : Trace) (LT : Bins j → Trace) : Prop where
  valid : ∀ hv l, LayOK hv (lay hv l) (stp hv l)
  equiv : ∀ (γ : Equiv.Perm (Fin n)) hv l,
    lay (hv ∘ γ) (act γ l) = relab γ (lay hv l) ∧ stp (hv ∘ γ) (act γ l) = relab γ (stp hv l)
  theta : ThetaOK θ
  build : ∀ (O : Oracle w) (I : Fin n → Elem w), DistinctKeys I →
    Good O I → ∃ μ : PMF ((Λ₁ × Equiv.Perm (Fin m₁)) × Trace × Regs w K × Mem w),
      (PMF.uniformOfFintype (Equiv.Perm (Fin n))).bind (fun π =>
        M.run O fuel (setIn (fun _ => Word.zero w) buildCmd) (loadArr (I ∘ π))) =
        μ.map (fun x => some (x.2.2.1, x.2.2.2, x.2.1)) ∧
      μ.map (fun x => (x.1, x.2.1)) =
        (PMF.uniformOfFintype (Λ₁ × Equiv.Perm (Fin m₁))).bind (fun l => ν.map fun t => (l, t)) ∧
      ∀ x ∈ μ.support,
        Rep O (lay (hvec (H O) I) x.1.1) (dropS (placedSet (stp (hvec (H O) I) x.1.1)) I)
          x.2.2.1 x.2.2.2 ∧
        readArrAt (3 * n) m₁ x.2.2.2 = placeArr I (stp (hvec (H O) I) x.1.1 ∘ ⇑x.1.2)
  lookup : ∀ (O : Oracle w) ℓ X r m (k c : Word w), (c = Word.ofNat w 1 ∨ c = Word.ofNat w 2) →
    Rep O ℓ X r m → ∃ r' m',
    M.run O fuel (setIn r ![Word.ofNat w 1, k, c]) m = PMF.pure (some (r', m', LT (H O k))) ∧
      answer r' = idealAnswer X (some k) ∧ Rep O ℓ (unvisited X [some k]) r' m'
  lookupNone : ∀ (O : Oracle w) ℓ X r m, Rep O ℓ X r m →
    ∃ f : Bins j → Regs w K × Mem w,
      M.run O fuel (setIn r (lookupCmd none)) m =
        (PMF.uniformOfFintype _).map (fun b => some ((f b).1, (f b).2, LT b)) ∧
      ∀ b, answer (f b).1 = none ∧ Rep O ℓ X (f b).1 (f b).2
  extract : ∀ (O : Oracle w) ℓ X r m, Rep O ℓ X r m → ∃ g : List Bool → Regs w K × Mem w,
    M.run O fuel (setIn r extractCmd) m =
      (seqSub n (cntM (marks ℓ X))).map (fun bits => some ((g bits).1, (g bits).2, te)) ∧
    ∀ bits ∈ (seqSub n (cntM (marks ℓ X))).support,
      readArr n (g bits).2 = outArr ℓ X (θ (marks ℓ X) bits)
theorem map_congr_supp {α β : Type*} (p : PMF α) (f g : α → β) (h : ∀ x ∈ p.support, f x = g x) :
    p.map f = p.map g := by
  ext y; simp only [PMF.map_apply]
  refine tsum_congr fun a => ?_
  by_cases ha : a ∈ p.support
  · rw [h a ha]
  · rw [PMF.mem_support_iff, not_not] at ha; simp [ha]
theorem unv_snoc (I : Fin n → Elem w) (Q : List (Option (Word w))) (q : Option (Word w)) :
    unvisited (unvisited I Q) [q] = unvisited I (Q ++ [q]) := by
  have := unvisited_comp_snoc I Q 1 q
  simpa using this
theorem idealAnswer_unv1 (I : Fin n → Elem w) (hI : DistinctKeys I) (Q : List (Option (Word w)))
    (k : Word w) (hk : some k ∉ Q) :
    idealAnswer (unvisited I Q) (some k) = idealAnswer I (some k) := by
  have := idealAnswer_unv I hI Q 1 k hk
  simpa using this
theorem unv_none (I : Fin n → Elem w) (Q : List (Option (Word w))) :
    unvisited (unvisited I Q) [none] = unvisited I Q := by
  classical
  funext i; unfold unvisited
  rcases h : I i with _ | ⟨k, v⟩
  · simp
  · simp only; split_ifs <;> simp_all
section hybrid
variable {M : Machine w K} {fuel j m₁ L : ℕ} {H : Oracle w → Word w → Bins j}
  {Λ₁ : Type} [Fintype Λ₁] [Nonempty Λ₁] {act : Equiv.Perm (Fin n) → Equiv.Perm Λ₁}
  {lay : (Fin n → Option (Bins j)) → Λ₁ → Fin L → Option (Fin n)}
  {stp : (Fin n → Option (Bins j)) → Λ₁ → Fin m₁ → Option (Fin n)}
  {ν : PMF Trace} {θ : (Fin L → Bool) → List Bool → Fin n → Option (Fin L)}
  {Rep : Oracle w → (Fin L → Option (Fin n)) → (Fin n → Elem w) → Regs w K → Mem w → Prop}
  {Good : Oracle w → (Fin n → Elem w) → Prop} {te : Trace} {LT : Bins j → Trace}
noncomputable def extB (θ : (Fin L → Bool) → List Bool → Fin n → Option (Fin L)) (te tb : Trace)
    (S₁ : Fin m₁ → Elem w) (S₂ : Fin 0 → Elem w) (ℓ : Fin L → Option (Fin n))
    (X : Fin n → Elem w) (h : LHist w) : PMF (Option (OutcomeX w n m₁ 0)) :=
  (seqSub n (cntM (marks ℓ X))).map fun bits =>
    some (tb, S₁, S₂, h, outArr ℓ X (θ (marks ℓ X) bits), te)
theorem lookupsB_eq (hw : 2 ≤ w)
    (S : SpecB M fuel j m₁ L H Λ₁ act lay stp ν θ Rep Good te LT) (a : OblivHT.Adversary w n)
    (ha : Valid a) (O : Oracle w) (ℓ : Fin L → Option (Fin n)) (St0 : Finset (Fin n))
    (S₁ : Fin m₁ → Elem w) (hS₁ : StashOK a.input St0 S₁) (S₂ : Fin 0 → Elem w) (tb : Trace) :
    ∀ T (h : LHist w) r m, Rep O ℓ (unvisited (dropS St0 a.input) (queried a h)) r m →
      (realLookupsX M fuel O a S₁ S₂ T r m h).bind (fun
        | none => PMF.pure none
        | some (r2, m2, h') => (M.run O fuel (setIn r2 extractCmd) m2).map fun
          | none => none
          | some (_, m3, te') => some (tb, S₁, S₂, h', readArr n m3, te')) =
        (OblivRAMLib.realP a.next (nx j LT a) (H O) T h).bind (fun h' =>
          extB θ te tb S₁ S₂ ℓ (unvisited (dropS St0 a.input) (queried a h')) h') := by
  set J := dropS St0 a.input
  have hJ : DistinctKeys J := dropS_distinct St0 a.input ha.1
  intro T
  induction T with
  | zero =>
    intro h r m hR
    obtain ⟨g, hrun, hread⟩ := S.extract O _ _ r m hR
    simp only [realLookupsX, PMF.pure_bind, hrun, OblivRAMLib.realP, PMF.map_comp]
    unfold extB
    apply map_congr_supp
    intro bits hb
    simp only [Function.comp]
    rw [hread bits hb]
  | succ T ih =>
    intro h r m hR
    have hkq : ∀ k, a.next h = some k → some k ∉ queried a h := fun k hk => ha.2 h k hk
    cases hq : a.next h with
    | some k =>
      obtain ⟨c, hc, hcmd⟩ := lookupCmdX_some S₁ S₂ k
      obtain ⟨r', m', hrun, hans, hR'⟩ := S.lookup O _ _ r m k c hc hR
      rw [idealAnswer_unv1 _ hJ _ _ (hkq k hq)] at hans
      rw [unv_snoc] at hR'
      have hR2 : Rep O ℓ (unvisited J (queried a (nx j LT a h (H O k)))) r' m' := by
        unfold nx; rw [queried_snoc, hq]; exact hR'
      simp only [realLookupsX, hq, hcmd, hrun, PMF.pure_bind, OblivRAMLib.realP]
      rw [← ih _ r' m' hR2]
      unfold nx; rw [hans, hq, comb_ok a.input ha.1 St0 S₁ hS₁ S₂ k]
    | none =>
      obtain ⟨f, hrun, hf⟩ := S.lookupNone O _ _ r m hR
      have hcmd : lookupCmdX S₁ S₂ (none : Option (Word w)) = lookupCmd none := rfl
      simp only [realLookupsX, hq, hcmd, hrun, OblivRAMLib.realP, PMF.bind_map, PMF.map_bind,
        PMF.bind_bind]
      refine congrArg (PMF.bind _) (funext fun b => ?_)
      simp only [Function.comp, PMF.pure_bind]
      have hR2 : Rep O ℓ (unvisited J (queried a (nx j LT a h b))) (f b).1 (f b).2 := by
        unfold nx; rw [queried_snoc, hq, ← unv_snoc, unv_none]; exact (hf b).2
      rw [← ih _ _ _ hR2]
      unfold nx; rw [(hf b).1, hq]; rfl
theorem stashOK_of {m₁ : ℕ} (I : Fin n → Elem w) (s : Fin m₁ → Option (Fin n))
    (hs : ∀ p q i, s p = some i → s q = some i → p = q) (τ : Equiv.Perm (Fin m₁)) :
    StashOK I (placedSet s) (placeArr I (s ∘ ⇑τ)) := by
  refine ⟨s ∘ ⇑τ, ⟨fun p q i hp hq => τ.injective (hs _ _ i hp hq), fun p i hp => ?_, fun i hi => ?_⟩, rfl⟩
  · rw [mem_placedSet]; exact ⟨τ p, hp⟩
  · rw [mem_placedSet] at hi
    obtain ⟨p, hp⟩ := hi
    exact ⟨τ.symm p, by simp [hp]⟩
noncomputable def hyb (j m₁ L : ℕ) (H : Oracle w → Word w → Bins j) (Λ₁ : Type) [Fintype Λ₁]
    [Nonempty Λ₁] (lay : (Fin n → Option (Bins j)) → Λ₁ → Fin L → Option (Fin n))
    (stp : (Fin n → Option (Bins j)) → Λ₁ → Fin m₁ → Option (Fin n)) (ν : PMF Trace)
    (θ : (Fin L → Bool) → List Bool → Fin n → Option (Fin L)) (te : Trace) (LT : Bins j → Trace)
    (a : OblivHT.Adversary w n) (T : ℕ) (O : Oracle w) : PMF (Option (OutcomeX w n m₁ 0)) :=
  ((PMF.uniformOfFintype (Λ₁ × Equiv.Perm (Fin m₁))).bind (fun l => ν.map fun t => (l, t))).bind
    fun lt => (OblivRAMLib.realP a.next (nx j LT a) (H O) T []).bind fun h =>
      extB θ te lt.2 (placeArr a.input (stp (hvec (H O) a.input) lt.1.1 ∘ ⇑lt.1.2))
        (fun i => i.elim0) (lay (hvec (H O) a.input) lt.1.1)
        (unvisited (dropS (placedSet (stp (hvec (H O) a.input) lt.1.1)) a.input) (queried a h)) h
theorem realB_eq (hw : 2 ≤ w) (S : SpecB M fuel j m₁ L H Λ₁ act lay stp ν θ Rep Good te LT)
    (a : OblivHT.Adversary w n) (ha : Valid a) (O : Oracle w) (hG : Good O a.input) (T : ℕ) :
    (PMF.uniformOfFintype (Equiv.Perm (Fin n))).bind (fun π => realWithX m₁ 0 M fuel O a T π) =
      hyb j m₁ L H Λ₁ lay stp ν θ te LT a T O := by
  obtain ⟨μ, hrun, hlaw, hR⟩ := S.build O a.input ha.1 hG
  unfold realWithX hyb
  rw [← PMF.bind_bind, hrun, PMF.bind_map, ← hlaw, PMF.bind_map]
  apply bind_congr_support
  intro x hx
  simp only [Function.comp]
  obtain ⟨hRx, hSx⟩ := hR x hx
  set s := stp (hvec (H O) a.input) x.1.1
  have hS₁ := stashOK_of a.input s (S.valid (hvec (H O) a.input) x.1.1).2.1 x.1.2
  rw [← hSx] at hS₁
  have hR' : Rep O (lay (hvec (H O) a.input) x.1.1)
      (unvisited (dropS (placedSet s) a.input) (queried a [])) x.2.2.1 x.2.2.2 := by
    have hq : queried a [] = [] := rfl
    rw [hq, unvisited_nil]; exact hRx
  have := lookupsB_eq hw S a ha O _ (placedSet s) _ hS₁ (readArrAt (3 * n + 3 * m₁) 0 x.2.2.2) x.2.1
    T [] x.2.2.1 x.2.2.2 hR'
  rw [fin0_eq (readArrAt (3 * n + 3 * m₁) 0 x.2.2.2) (fun i => i.elim0)] at this ⊢
  rw [← hSx]
  exact this
end hybrid
end SmallX
end
section
namespace OblivRAMLib.CuckooHT
open OblivRAM OblivHT OblivRAMLib.TwoChoice OptBins
open OblivCircuit (uprob)
variable {w n : ℕ}
def keyOf : Elem w → Word w
  | some (k, _) => k
  | none => Word.zero w
def GoodC (j s : ℕ) (O : Oracle w) (I : Fin n → Elem w) : Prop :=
  ∃ asg : Fin n → Option (Fin (2 ^ j)),
    (∀ i k v, I i = some (k, v) →
      asg i = none ∨ asg i = some (hsh j O k).1 ∨ asg i = some (hsh j O k).2) ∧
    (∀ i i', asg i ≠ none → asg i = asg i' → i = i') ∧
    (Finset.univ.filter fun i => I i ≠ none ∧ asg i = none).card ≤ s
theorem goodC_bound (hw : 1 ≤ w) {j s : ℕ} (hj : j ≤ w) (hn : 0 < n) (hm : 16 * n ≤ 2 ^ j)
    (I : Fin n → Elem w) (hI : DistinctKeys I) :
    ((PMF.uniformOfFintype (Oracle w)).toOuterMeasure {O | ¬ GoodC j s O I}).toReal ≤
      4 * ((s + 1).factorial : ℝ) / (32 * (n : ℝ)) ^ (s + 1) := by
  classical
  have hu := uniform_prob_eq (α := Oracle w) (fun O => ¬ GoodC j s O I)
  rw [hu]
  set R := Finset.univ.filter fun i => I i ≠ none with hR
  set n' := R.card
  let e : Fin n' ≃ R := R.equivFin.symm
  let kt : Fin n' → Word w := fun t => keyOf (I (e t))
  have hreal : ∀ t, ∃ v, I (e t) = some (kt t, v) := by
    intro t
    have := (Finset.mem_filter.mp (e t).2).2
    rcases h : I (e t) with _ | ⟨k, v⟩
    · exact absurd h this
    · exact ⟨v, by simp [kt, h, keyOf]⟩
  have hz : Word.zero w ≠ Word.ofNat w 1 := by
    intro h
    have := congrArg Fin.val h
    simp only [Word.zero, Word.ofNat] at this
    rw [Nat.mod_eq_of_lt (Nat.one_lt_two_pow (by omega))] at this
    exact absurd this (by norm_num)
  have hkt : Function.Injective kt := by
    intro t t' h
    obtain ⟨v, hv⟩ := hreal t
    obtain ⟨v', hv'⟩ := hreal t'
    rw [h] at hv
    exact e.injective (Subtype.ext (hI _ _ _ _ _ hv hv'))
  have hinj : Function.Injective (Sum.elim (fun t => hp0 (kt t)) (fun t => hp1 (kt t))) := by
    rintro (x | x) (y | y) hxy
    · have := congrFun hxy 0; simp [hp0] at this; rw [hkt this]
    · have := congrFun hxy 1; simp [hp0, hp1] at this; exact absurd this hz
    · have := congrFun hxy 1; simp [hp0, hp1] at this; exact absurd this.symm hz
    · have := congrFun hxy 0; simp [hp1] at this; rw [hkt this]
  have hnn : n' ≤ n := by
    calc n' ≤ (Finset.univ : Finset (Fin n)).card := Finset.card_le_card (Finset.filter_subset _ _)
      _ = n := by simp
  have hb := oracle_cuckoo_fail_le (s := s) (k := n - n') hj (by omega)
    (by rw [Nat.add_sub_cancel' hnn]; exact hm) _ _ hinj
  rw [Nat.add_sub_cancel' hnn] at hb
  refine le_trans (uprob_mono ?_) hb
  intro O hG hV
  apply hG
  obtain ⟨a, h1, h2, h3⟩ := hV
  refine ⟨fun i => if h : I i ≠ none then a (e.symm ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩⟩) else none, ?_, ?_, ?_⟩
  · intro i k v hi
    have hne : I i ≠ none := by rw [hi]; simp
    simp only [dif_pos hne]
    set t := e.symm ⟨i, _⟩
    have het : (e t : Fin n) = i := by simp [t]
    have hk : kt t = k := by simp only [kt, het, hi, keyOf]
    rcases h1 t with h | h | h
    · exact Or.inl h
    · right; left; rw [h]; simp [hsh, hk]
    · right; right; rw [h]; simp [hsh, hk]
  · intro i i' hne heq
    have hi : I i ≠ none := by intro h; apply hne; simp [h]
    have hi' : I i' ≠ none := by intro h; rw [heq] at hne; apply hne; simp [h]
    simp only [dif_pos hi, dif_pos hi'] at hne heq
    have := h2 _ _ hne heq
    have := congrArg (fun t => (e t : Fin n)) this
    simpa using this
  · refine le_trans ?_ h3
    rcases Nat.eq_zero_or_pos n' with h0 | hpos
    · have hRe : R = ∅ := Finset.card_eq_zero.mp h0
      have : (Finset.univ.filter fun i => I i ≠ none ∧
          (if h : I i ≠ none then a (e.symm ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩⟩)
            else none) = none) = ∅ := by
        ext i
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty, iff_false,
          not_and]
        intro hne
        have : i ∈ R := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hne⟩
        rw [hRe] at this; simp at this
      rw [this]; simp
    refine Finset.card_le_card_of_injOn
      (fun i => if h : I i ≠ none then e.symm ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩⟩ else ⟨0, hpos⟩) ?_ ?_
    · intro i hi
      simp only [Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_ofPred_eq] at hi
      obtain ⟨hne, hnone⟩ := hi
      simp only [dif_pos hne] at hnone
      simp only [Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_ofPred_eq, dif_pos hne]
      exact hnone
    · intro i hi i' hi' heq
      simp only [Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_ofPred_eq] at hi hi'
      simp only [dif_pos hi.1, dif_pos hi'.1] at heq
      have := congrArg (fun t => (e t : Fin n)) heq
      simpa using this
end OblivRAMLib.CuckooHT
end
section
set_option autoImplicit false
namespace OblivRAMLib.CkGood
open OblivRAM OblivHT OblivRAMLib.TwoChoice OblivRAMLib.CuckooHT OblivRAMLib.CkPeel
variable {w n : ℕ}
def bOf (j : ℕ) (O : Oracle w) (X : Fin n → Elem w) (i : Fin n) (t : Fin 2) : ℕ :=
  if t = 0 then (hsh j O (keyOf (X i))).1.val else (hsh j O (keyOf (X i))).2.val
theorem goodC_defic (j s : ℕ) (O : Oracle w) (X : Fin n → Elem w) (hG : GoodC j s O X) :
    ∀ F : Finset (Fin n), (∀ i ∈ F, X i ≠ none) →
      F.card ≤ (binsOf (bOf j O X) F).card + s := by
  classical
  obtain ⟨asg, h1, h2, h3⟩ := hG
  intro F hF
  have hsplit := Finset.card_filter_add_card_filter_not (s := F) (fun i => asg i ≠ none)
  have hU : (F.filter fun i => ¬ asg i ≠ none).card ≤ s := by
    refine le_trans (Finset.card_le_card ?_) h3
    intro i hi
    simp only [Finset.mem_filter, not_not] at hi
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    exact ⟨hF i hi.1, hi.2⟩
  have hA : (F.filter fun i => asg i ≠ none).card ≤ (binsOf (bOf j O X) F).card := by
    refine Finset.card_le_card_of_injOn (fun i => ((asg i).getD 0).val) ?_ ?_
    · intro i hi
      simp only [Finset.coe_filter, Set.mem_setOf_eq] at hi
      obtain ⟨hiF, hne⟩ := hi
      obtain ⟨⟨k, v⟩, hx⟩ := Option.ne_none_iff_exists'.mp (hF i hiF)
      simp only [binsOf, Finset.coe_biUnion, Finset.coe_insert, Finset.coe_singleton,
        Set.mem_iUnion, Set.mem_insert_iff, Set.mem_singleton_iff, Finset.mem_coe]
      refine ⟨i, hiF, ?_⟩
      rcases h1 i k v hx with h | h | h
      · exact absurd h hne
      · left; simp [h, bOf, hx, keyOf]
      · right; simp [h, bOf, hx, keyOf]
    · intro i hi i' hi' he
      simp only [Finset.coe_filter, Set.mem_setOf_eq] at hi hi'
      obtain ⟨a, ha⟩ := Option.ne_none_iff_exists'.mp hi.2
      obtain ⟨a', ha'⟩ := Option.ne_none_iff_exists'.mp hi'.2
      simp only [ha, ha', Option.getD_some] at he
      have : a = a' := Fin.ext he
      exact h2 i i' hi.2 (by rw [ha, ha', this])
  omega
end OblivRAMLib.CkGood
end
section
set_option autoImplicit false
namespace SmallX.PLay
open OblivRAMLib.CkPeel Finset
variable {n M : ℕ}
noncomputable def Qinv (Q : Fin n ↪ Fin M) (q : Fin M) : Option (Fin n) := by
  classical exact if h : ∃ i, Q i = q then some (Classical.choose h) else none
theorem Qinv_eq_some (Q : Fin n ↪ Fin M) (q : Fin M) (i : Fin n) : Qinv Q q = some i ↔ Q i = q := by
  classical
  unfold Qinv
  constructor
  · intro h
    split_ifs at h with h1
    · cases h; exact Classical.choose_spec h1
  · intro h
    rw [dif_pos ⟨i, h⟩]
    congr 1
    exact Q.injective ((Classical.choose_spec (⟨i, h⟩ : ∃ i, Q i = q)).trans h.symm)
theorem Qinv_Q (Q : Fin n ↪ Fin M) (i : Fin n) : Qinv Q (Q i) = some i := (Qinv_eq_some Q _ i).2 rfl
def actE (γ : Equiv.Perm (Fin n)) : Equiv.Perm (Fin n ↪ Fin M) where
  toFun Q := γ.toEmbedding.trans Q
  invFun Q := γ.symm.toEmbedding.trans Q
  left_inv Q := by ext i; simp
  right_inv Q := by ext i; simp
theorem actE_apply (γ : Equiv.Perm (Fin n)) (Q : Fin n ↪ Fin M) (i : Fin n) :
    actE γ Q i = Q (γ i) := rfl
theorem Qinv_act (γ : Equiv.Perm (Fin n)) (Q : Fin n ↪ Fin M) (q : Fin M) :
    Qinv (actE γ Q) q = Option.map γ.symm (Qinv Q q) := by
  rcases h : Qinv Q q with _ | i
  · rcases h' : Qinv (actE γ Q) q with _ | i'
    · rfl
    · exfalso
      have := (Qinv_eq_some _ _ _).1 h'
      rw [actE_apply] at this
      have h2 := (Qinv_eq_some Q q (γ i')).2 this
      rw [h] at h2; cases h2
  · have := (Qinv_eq_some Q q i).1 h
    simp only [Option.map_some]
    exact (Qinv_eq_some _ _ _).2 (by rw [actE_apply]; simp [this])
noncomputable def seqQ {β : Type} (hv : Fin n → Option β) (Q : Fin n ↪ Fin M) : Fin M → Option β :=
  fun q => (Qinv Q q).bind hv
theorem seqQ_act {β : Type} (γ : Equiv.Perm (Fin n)) (hv : Fin n → Option β) (Q : Fin n ↪ Fin M) :
    seqQ (hv ∘ γ) (actE γ Q) = seqQ hv Q := by
  funext q; unfold seqQ; rw [Qinv_act]
  rcases Qinv Q q with _ | i <;> simp
theorem seqQ_Q {β : Type} (hv : Fin n → Option β) (Q : Fin n ↪ Fin M) (i : Fin n) :
    seqQ hv Q (Q i) = hv i := by simp [seqQ, Qinv_Q]
variable {j : ℕ}
def bq (e : Fin M → Option (Bins j)) (q : Fin M) (t : Fin 2) : ℕ :=
  match e q with
  | some p => if t = 0 then p.1.val else p.2.val
  | none => 0
def st0 (e : Fin M → Option (Bins j)) : Fin M → ℕ := fun q => if (e q).isSome then 1 else 0
def stR (R : ℕ) (e : Fin M → Option (Bins j)) : Fin M → ℕ := iter (bq e) R (st0 e)
noncomputable def pick (P : Fin M → Prop) [DecidablePred P] : Option (Fin M) :=
  if h : (univ.filter P).Nonempty then some ((univ.filter P).min' h) else none
theorem pick_spec (P : Fin M → Prop) [DecidablePred P] (q : Fin M) (h : pick P = some q) : P q := by
  unfold pick at h
  split_ifs at h with h1
  cases h
  exact (mem_filter.1 (min'_mem _ h1)).2
theorem pick_unique (P : Fin M → Prop) [DecidablePred P] (q : Fin M) (hq : P q)
    (hu : ∀ q', P q' → q' = q) : pick P = some q := by
  have h1 : (univ.filter P).Nonempty := ⟨q, mem_filter.2 ⟨mem_univ _, hq⟩⟩
  unfold pick; rw [dif_pos h1]
  congr 1
  exact hu _ (mem_filter.1 (min'_mem _ h1)).2
def rk (P : Fin M → Prop) [DecidablePred P] (q : Fin M) : ℕ := (univ.filter fun q' => q' < q ∧ P q').card
theorem rk_inj (P : Fin M → Prop) [DecidablePred P] (q q' : Fin M) (hq : P q) (hq' : P q')
    (h : rk P q = rk P q') : q = q' := by
  by_contra hne
  rcases lt_or_gt_of_ne hne with hlt | hlt
  · have : rk P q < rk P q' := by
      unfold rk
      apply Finset.card_lt_card
      refine ⟨fun x hx => ?_, fun hsub => ?_⟩
      · simp only [mem_filter, mem_univ, true_and] at hx ⊢; exact ⟨lt_trans hx.1 hlt, hx.2⟩
      · have := hsub (mem_filter.2 ⟨mem_univ _, hlt, hq⟩); simp at this
    omega
  · have : rk P q' < rk P q := by
      unfold rk
      apply Finset.card_lt_card
      refine ⟨fun x hx => ?_, fun hsub => ?_⟩
      · simp only [mem_filter, mem_univ, true_and] at hx ⊢; exact ⟨lt_trans hx.1 hlt, hx.2⟩
      · have := hsub (mem_filter.2 ⟨mem_univ _, hlt, hq'⟩); simp at this
    omega
theorem rk_lt (P : Fin M → Prop) [DecidablePred P] (q : Fin M) (hq : P q) :
    rk P q < (univ.filter P).card := by
  unfold rk
  apply Finset.card_lt_card
  refine ⟨fun x hx => ?_, fun hsub => ?_⟩
  · simp only [mem_filter, mem_univ, true_and] at hx ⊢; exact hx.2
  · have := hsub (mem_filter.2 ⟨mem_univ _, hq⟩); simp at this
noncomputable def tabG (R : ℕ) (e : Fin M → Option (Bins j)) (t : Fin (3 * 2 ^ j)) : Option (Fin M) :=
  pick (fun q => held (bq e) (stR R e) q (t.val / 3) ∧
    rk (fun q' => held (bq e) (stR R e) q' (t.val / 3)) q = t.val % 3)
noncomputable def stsG {m₁ : ℕ} (R : ℕ) (e : Fin M → Option (Bins j)) (k : Fin m₁) : Option (Fin M) :=
  pick (fun q => stR R e q = 1 ∧ rk (fun q' => stR R e q' = 1) q = k.val)
noncomputable def tabF (e : Fin M → Option (Bins j)) (t : Fin (3 * 2 ^ j)) : Option (Fin M) :=
  pick (fun q => (e q).isSome ∧ rk (fun q' => (e q').isSome) q = t.val)
noncomputable def tabQ (m₁ R : ℕ) (e : Fin M → Option (Bins j)) : Fin (3 * 2 ^ j) → Option (Fin M) :=
  if nAct (stR R e) ≤ m₁ then tabG R e else tabF e
noncomputable def stsQ (m₁ R : ℕ) (e : Fin M → Option (Bins j)) : Fin m₁ → Option (Fin M) :=
  if nAct (stR R e) ≤ m₁ then stsG R e else fun _ => none
noncomputable def layB (m₁ R : ℕ) (hv : Fin n → Option (Bins j)) (Q : Fin n ↪ Fin M) :
    Fin (3 * 2 ^ j) → Option (Fin n) := fun t => (tabQ m₁ R (seqQ hv Q) t).bind (Qinv Q)
noncomputable def stpB (m₁ R : ℕ) (hv : Fin n → Option (Bins j)) (Q : Fin n ↪ Fin M) :
    Fin m₁ → Option (Fin n) := fun k => (stsQ m₁ R (seqQ hv Q) k).bind (Qinv Q)
theorem layB_equiv (m₁ R : ℕ) (γ : Equiv.Perm (Fin n)) (hv : Fin n → Option (Bins j))
    (Q : Fin n ↪ Fin M) :
    layB m₁ R (hv ∘ γ) (actE γ Q) = relab γ (layB m₁ R hv Q) ∧
      stpB m₁ R (hv ∘ γ) (actE γ Q) = relab γ (stpB m₁ R hv Q) := by
  constructor
  · funext t; unfold layB relab; rw [seqQ_act]; simp only [Function.comp_apply]
    rcases tabQ m₁ R (seqQ hv Q) t with _ | q
    · rfl
    · simp only [Option.bind_some, Qinv_act]
  · funext t; unfold stpB relab; rw [seqQ_act]; simp only [Function.comp_apply]
    rcases stsQ m₁ R (seqQ hv Q) t with _ | q
    · rfl
    · simp only [Option.bind_some, Qinv_act]
def QOK {m₁ : ℕ} (e : Fin M → Option (Bins j)) (tab : Fin (3 * 2 ^ j) → Option (Fin M))
    (sts : Fin m₁ → Option (Fin M)) : Prop :=
  (∀ t t' q, tab t = some q → tab t' = some q → t = t') ∧
  (∀ k k' q, sts k = some q → sts k' = some q → k = k') ∧
  (∀ t k q, tab t = some q → sts k = some q → False) ∧
  (∀ q, (e q).isSome ↔ ((∃ t, tab t = some q) ∨ (∃ k, sts k = some q)))
section states
variable (e : Fin M → Option (Bins j))
theorem step_le3 (st : Fin M → ℕ) (h : ∀ q, st q ≤ 3) (q : Fin M) : step (bq e) st q ≤ 3 := by
  unfold step; split_ifs <;> first | omega | exact h q
theorem step_zero (st : Fin M → ℕ) (q : Fin M) : step (bq e) st q = 0 ↔ st q = 0 := by
  unfold step; split_ifs with h1 <;> simp [h1]
theorem stR_le3 : ∀ (R : ℕ) (q : Fin M), stR R e q ≤ 3
  | 0, q => by unfold stR iter st0; simp only [Function.iterate_zero, id]; split_ifs <;> omega
  | R + 1, q => by
    unfold stR iter; rw [Function.iterate_succ_apply']
    exact step_le3 e _ (fun q => stR_le3 R q) q
theorem stR_zero : ∀ (R : ℕ) (q : Fin M), stR R e q = 0 ↔ (e q).isSome = false
  | 0, q => by unfold stR iter st0; simp only [Function.iterate_zero, id]; split_ifs with h <;> simp_all
  | R + 1, q => by
    unfold stR iter; rw [Function.iterate_succ_apply', step_zero]
    exact stR_zero R q
theorem held_unique (st : Fin M → ℕ) (q : Fin M) (v v' : ℕ) (h : held (bq e) st q v)
    (h' : held (bq e) st q v') : v = v' := by
  unfold held at h h'
  rcases h with ⟨h1, rfl⟩ | ⟨h1, rfl⟩ <;> rcases h' with ⟨h2, h3⟩ | ⟨h2, h3⟩ <;> first | omega | exact h3.symm
theorem bq_lt (q : Fin M) (hq : (e q).isSome = true) (t : Fin 2) : bq e q t < 2 ^ j := by
  unfold bq
  rcases h : e q with _ | p
  · rw [h] at hq; simp at hq
  · simp only; split_ifs
    · exact p.1.2
    · exact p.2.2
theorem held_real (R : ℕ) (q : Fin M) (v : ℕ) (h : held (bq e) (stR R e) q v) :
    (e q).isSome = true ∧ v < 2 ^ j := by
  have hne : stR R e q ≠ 0 := by unfold held at h; rcases h with ⟨h1, _⟩ | ⟨h1, _⟩ <;> omega
  have hr : (e q).isSome = true := by
    by_contra hc; exact hne ((stR_zero e R q).2 (by simpa using hc))
  refine ⟨hr, ?_⟩
  unfold held at h
  rcases h with ⟨_, rfl⟩ | ⟨_, rfl⟩
  · exact bq_lt e q hr 0
  · exact bq_lt e q hr 1
theorem hold_le3 (R : ℕ) (v : ℕ) : hold (bq e) (stR R e) v ≤ 3 :=
  (inv_iter (bq e) (st0 e) (fun q => by unfold st0; split_ifs <;> omega) R v).1
end states
theorem tabG_ok {m₁ : ℕ} (R : ℕ) (e : Fin M → Option (Bins j)) (hm : nAct (stR R e) ≤ m₁) :
    QOK e (tabG R e) (stsG (m₁ := m₁) R e) := by
  classical
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro t t' q h h'
    obtain ⟨h1, h2⟩ := pick_spec _ q h
    obtain ⟨h1', h2'⟩ := pick_spec _ q h'
    have hv := held_unique e _ q _ _ h1 h1'
    rw [hv] at h2
    apply Fin.ext
    have := Nat.div_add_mod t.val 3; have := Nat.div_add_mod t'.val 3
    rw [h2] at h2'; omega
  · intro k k' q h h'
    obtain ⟨_, h2⟩ := pick_spec _ q h
    obtain ⟨_, h2'⟩ := pick_spec _ q h'
    exact Fin.ext (h2.symm.trans h2')
  · intro t k q h h'
    obtain ⟨h1, _⟩ := pick_spec _ q h
    obtain ⟨h1', _⟩ := pick_spec _ q h'
    unfold held at h1; rcases h1 with ⟨h3, _⟩ | ⟨h3, _⟩ <;> omega
  · intro q
    constructor
    · intro hr
      have hne : stR R e q ≠ 0 := fun h0 => by rw [(stR_zero e R q).1 h0] at hr; simp at hr
      have hle := stR_le3 e R q
      by_cases h1 : stR R e q = 1
      · right
        have hlt : rk (fun q' => stR R e q' = 1) q < m₁ :=
          lt_of_lt_of_le (rk_lt (fun q' => stR R e q' = 1) q h1) hm
        refine ⟨⟨_, hlt⟩, pick_unique _ q ⟨h1, rfl⟩ ?_⟩
        rintro q' ⟨hq'1, hq'2⟩
        exact rk_inj _ q' q hq'1 h1 hq'2
      · left
        obtain ⟨v, hv⟩ : ∃ v, held (bq e) (stR R e) q v := by
          by_cases h2 : stR R e q = 2
          · exact ⟨bq e q 0, Or.inl ⟨h2, rfl⟩⟩
          · exact ⟨bq e q 1, Or.inr ⟨by omega, rfl⟩⟩
        have hvl := (held_real e R q v hv).2
        set r := rk (fun q' => held (bq e) (stR R e) q' v) q
        have hr3 : r < 3 := lt_of_lt_of_le (rk_lt _ q hv) (hold_le3 e R v)
        have ht : 3 * v + r < 3 * 2 ^ j := by omega
        have hd : (3 * v + r) / 3 = v := by omega
        have hm3 : (3 * v + r) % 3 = r := by omega
        refine ⟨⟨3 * v + r, ht⟩, pick_unique _ q ⟨by simp only [hd]; exact hv, by simp only [hd, hm3]; rfl⟩ ?_⟩
        rintro q' ⟨hq'1, hq'2⟩
        simp only [hd, hm3] at hq'1 hq'2
        exact rk_inj _ q' q hq'1 hv hq'2
    · rintro (⟨t, ht⟩ | ⟨k, hk⟩)
      · exact (held_real e R q _ (pick_spec _ q ht).1).1
      · have h1 := (pick_spec _ q hk).1
        by_contra hc
        have := (stR_zero e R q).2 (by simpa using hc); omega
theorem tabF_ok {m₁ : ℕ} (e : Fin M → Option (Bins j))
    (hc : (univ.filter fun q => (e q).isSome).card ≤ 3 * 2 ^ j) :
    QOK e (tabF e) (fun _ : Fin m₁ => none) := by
  classical
  refine ⟨?_, fun k k' q h => by simp at h, fun t k q _ h => by simp at h, ?_⟩
  · intro t t' q h h'
    obtain ⟨_, h2⟩ := pick_spec _ q h
    obtain ⟨_, h2'⟩ := pick_spec _ q h'
    exact Fin.ext (h2.symm.trans h2')
  · intro q
    constructor
    · intro hr
      left
      have hlt := lt_of_lt_of_le (rk_lt (fun q' => (e q').isSome) q hr) hc
      refine ⟨⟨_, hlt⟩, pick_unique _ q ⟨hr, rfl⟩ ?_⟩
      rintro q' ⟨hq'1, hq'2⟩
      exact rk_inj _ q' q hq'1 hr hq'2
    · rintro (⟨t, ht⟩ | ⟨k, hk⟩)
      · exact (pick_spec _ q ht).1
      · simp at hk
theorem bindQ (Q : Fin n ↪ Fin M) (x : Option (Fin M)) (i : Fin n) :
    x.bind (Qinv Q) = some i ↔ x = some (Q i) := by
  rcases x with _ | q
  · simp
  · simp only [Option.bind_some, Qinv_eq_some, Option.some.injEq]; exact eq_comm
theorem card_reals (hv : Fin n → Option (Bins j)) (Q : Fin n ↪ Fin M) :
    (univ.filter fun q => (seqQ hv Q q).isSome).card ≤ n := by
  classical
  calc (univ.filter fun q => (seqQ hv Q q).isSome).card ≤ (univ.image Q).card := by
        apply Finset.card_le_card
        intro q hq
        simp only [mem_filter, mem_univ, true_and] at hq
        unfold seqQ at hq
        rcases h : Qinv Q q with _ | i
        · rw [h] at hq; simp at hq
        · exact mem_image.2 ⟨i, mem_univ _, (Qinv_eq_some Q q i).1 h⟩
    _ ≤ n := by simpa using Finset.card_image_le (s := (univ : Finset (Fin n))) (f := Q)
theorem tabQ_ok (m₁ R : ℕ) (e : Fin M → Option (Bins j))
    (hc : (univ.filter fun q => (e q).isSome).card ≤ 3 * 2 ^ j) :
    QOK e (tabQ m₁ R e) (stsQ m₁ R e) := by
  unfold tabQ stsQ
  split_ifs with h
  · exact tabG_ok R e h
  · exact tabF_ok e hc
theorem layB_ok (m₁ R : ℕ) (hnL : n ≤ 3 * 2 ^ j) (hv : Fin n → Option (Bins j)) (Q : Fin n ↪ Fin M) :
    LayOK hv (layB m₁ R hv Q) (stpB m₁ R hv Q) := by
  obtain ⟨h1, h2, h3, h4⟩ := tabQ_ok m₁ R (seqQ hv Q) (le_trans (card_reals hv Q) hnL)
  refine ⟨fun t t' i ha hb => ?_, fun p p' i ha hb => ?_, fun t p i ha hb => ?_, fun i => ?_⟩
  · exact h1 t t' (Q i) ((bindQ Q _ i).1 ha) ((bindQ Q _ i).1 hb)
  · exact h2 p p' (Q i) ((bindQ Q _ i).1 ha) ((bindQ Q _ i).1 hb)
  · exact h3 t p (Q i) ((bindQ Q _ i).1 ha) ((bindQ Q _ i).1 hb)
  · have := h4 (Q i)
    rw [seqQ_Q] at this
    rw [this]
    simp only [layB, stpB, bindQ]
def bI (hv : Fin n → Option (Bins j)) (i : Fin n) (t : Fin 2) : ℕ :=
  match hv i with
  | some p => if t = 0 then p.1.val else p.2.val
  | none => 0
def DefOK (hv : Fin n → Option (Bins j)) (s : ℕ) : Prop :=
  ∀ F : Finset (Fin n), (∀ i ∈ F, (hv i).isSome) → F.card ≤ (binsOf (bI hv) F).card + s
theorem bq_Q (hv : Fin n → Option (Bins j)) (Q : Fin n ↪ Fin M) (i : Fin n) (t : Fin 2) :
    bq (seqQ hv Q) (Q i) t = bI hv i t := by
  unfold bq bI; rw [seqQ_Q]
theorem nAct_le_reals (R : ℕ) (e : Fin M → Option (Bins j)) :
    nAct (stR R e) ≤ (univ.filter fun q => (e q).isSome).card := by
  apply Finset.card_le_card
  intro q hq
  simp only [mem_filter, mem_univ, true_and] at hq ⊢
  by_contra hc
  have := (stR_zero e R q).2 (by simpa using hc); omega
theorem nAct_le (hv : Fin n → Option (Bins j)) (Q : Fin n ↪ Fin M) (s R : ℕ) (hR : M < 2 ^ R)
    (hD : DefOK hv s) : nAct (stR R (seqQ hv Q)) ≤ 2 * s := by
  classical
  set e := seqQ hv Q
  refine active_iter_le (bq e) s (st0 e) ?_ R hR
  intro F hF
  have hreal : ∀ q ∈ F, ∃ i, Q i = q ∧ (hv i).isSome = true := by
    intro q hq
    have h1 := hF q hq
    unfold st0 at h1
    split_ifs at h1 with h2
    · unfold e seqQ at h2
      rcases h : Qinv Q q with _ | i
      · rw [h] at h2; simp at h2
      · refine ⟨i, (Qinv_eq_some Q q i).1 h, ?_⟩
        rw [h] at h2; simpa using h2
  set F' := univ.filter fun i => Q i ∈ F
  have hFF : F = F'.image Q := by
    ext q; constructor
    · intro hq; obtain ⟨i, rfl, _⟩ := hreal q hq
      exact mem_image.2 ⟨i, mem_filter.2 ⟨mem_univ _, hq⟩, rfl⟩
    · intro hq; obtain ⟨i, hi, rfl⟩ := mem_image.1 hq; exact (mem_filter.1 hi).2
  have hcard : F.card = F'.card := by rw [hFF, card_image_of_injective _ Q.injective]
  have hbins : binsOf (bq e) F = binsOf (bI hv) F' := by
    unfold binsOf; rw [hFF, Finset.image_biUnion]
    refine Finset.biUnion_congr rfl (fun i _ => ?_)
    simp only [e, bq_Q]
  have := hD F' (fun i hi => by
    obtain ⟨i', hi', hr⟩ := hreal (Q i) (mem_filter.1 hi).2
    rw [Q.injective hi'] at hr; exact hr)
  rw [hcard, hbins]; exact this
open OblivRAM OblivHT OblivRAMLib.TwoChoice OblivRAMLib.CuckooHT in
theorem defOK_of_goodC {w : ℕ} (s : ℕ) (O : Oracle w) (I : Fin n → Elem w)
    (hG : GoodC j s O I) : DefOK (hvec (hsh j O) I) s := by
  classical
  intro F hF
  have h := OblivRAMLib.CkGood.goodC_defic j s O I hG F (fun i hi h0 => by
    have := hF i hi; simp [hvec, h0] at this)
  have hb : binsOf (OblivRAMLib.CkGood.bOf j O I) F = binsOf (bI (hvec (hsh j O) I)) F := by
    unfold binsOf
    refine Finset.biUnion_congr rfl (fun i hi => ?_)
    have := hF i hi
    rcases hI : I i with _ | ⟨k, v⟩
    · simp [hvec, hI] at this
    · simp [OblivRAMLib.CkGood.bOf, bI, hvec, hI, keyOf]
  rw [← hb]; exact h
end SmallX.PLay
end
section
set_option autoImplicit false
namespace SmallX.PRank
open OblivCircuit OptCompactLib SmallX.Pack SmallX.PORP SmallX.PSort SmallX.PScan SmallX.PGC
open SmallX.PPeel OblivRAMLib.CkPeel Finset
open SmallX.PLay (rk)
variable {w : ℕ}
section count
variable {N : ℕ} (z : ℕ) (r : Fin N → ℕ → ℕ) (bin : Fin N → ℕ) (act : (ℕ → ℕ) → Bool)
  (A : Fin N → Prop) [DecidablePred A]
theorem cnt_kk1g (hN : N ≤ 2 ^ z) (h0 : ∀ y, r y 0 = y.val) (h1 : ∀ y, r y 1 = bin y)
    (hA : ∀ y, act (r y) = true ↔ A y) (x : Fin N) :
    cntG z (kk1 z) act r x = (univ.filter fun y => bin y = bin x ∧ y ≤ x ∧ A y).card := by
  unfold cntG; congr 1; apply filter_congr; intro y _
  simp only [kk1, h0, h1, hA]
  rw [div_lex _ _ _ (lt_of_lt_of_le y.2 hN), div_lex _ _ _ (lt_of_lt_of_le x.2 hN)]
  constructor
  · rintro ⟨hb, hle, ha⟩
    refine ⟨hb, ?_, ha⟩
    rw [hb] at hle
    exact Fin.le_iff_val_le_val.2 (by omega)
  · rintro ⟨hb, hle, ha⟩
    refine ⟨hb, ?_, ha⟩
    rw [hb]; have := Fin.le_iff_val_le_val.1 hle; omega
theorem cnt_kk0 (hN : N ≤ 2 ^ z) (h0 : ∀ y, r y 0 = y.val) (hA : ∀ y, act (r y) = true ↔ A y)
    (x : Fin N) : cntG z (fun f => f 0) act r x = (univ.filter fun y => y ≤ x ∧ A y).card := by
  unfold cntG; congr 1; apply filter_congr; intro y _
  simp only [h0, hA]
  rw [Nat.div_eq_of_lt (lt_of_lt_of_le y.2 hN), Nat.div_eq_of_lt (lt_of_lt_of_le x.2 hN)]
  exact ⟨fun ⟨_, a, b⟩ => ⟨Fin.le_iff_val_le_val.2 a, b⟩, fun ⟨a, b⟩ => ⟨rfl, Fin.le_iff_val_le_val.1 a, b⟩⟩
end count
theorem card_le_rk {M : ℕ} (P : Fin M → Prop) [DecidablePred P] (q : Fin M) (hq : P q) :
    (univ.filter fun q' => q' ≤ q ∧ P q').card = rk P q + 1 := by
  unfold rk
  have : (univ.filter fun q' => q' ≤ q ∧ P q') = insert q (univ.filter fun q' => q' < q ∧ P q') := by
    ext q'; simp only [mem_filter, mem_univ, true_and, mem_insert]
    constructor
    · rintro ⟨h1, h2⟩
      rcases lt_or_eq_of_le h1 with h | h
      · exact Or.inr ⟨h, h2⟩
      · exact Or.inl h
    · rintro (rfl | ⟨h1, h2⟩)
      · exact ⟨le_rfl, hq⟩
      · exact ⟨h1.le, h2⟩
  rw [this, card_insert_of_notMem (by simp)]
variable {K : ℕ}
def holdI (st : Fin (2 ^ K) → ℕ) (y : Fin (2 ^ (K + 1))) : Prop := st (qOf y) = 2 + (tOf y).val
instance instFlatX12 (st : Fin (2 ^ K) → ℕ) (y : Fin (2 ^ (K + 1))) : Decidable (holdI st y) := by
  unfold holdI; infer_instance
theorem held_cnt (bn : Fin (2 ^ K) → Fin 2 → ℕ) (st : Fin (2 ^ K) → ℕ) (hst : ∀ q, st q ≤ 3)
    (y : Fin (2 ^ (K + 1))) (hy : holdI st y) :
    (univ.filter fun y' => bn (qOf y') (tOf y') = bn (qOf y) (tOf y) ∧ y' ≤ y ∧ holdI st y').card =
      rk (fun q' => held bn st q' (bn (qOf y) (tOf y))) (qOf y) + 1 := by
  classical
  rw [← card_le_rk _ _ (by
    unfold holdI at hy; unfold held
    rcases Nat.lt_or_ge (tOf y).val 1 with h | h
    · left; have : tOf y = 0 := Fin.ext (by omega)
      rw [this] at hy ⊢; exact ⟨hy, rfl⟩
    · right; have : tOf y = 1 := Fin.ext (by have := (tOf y).2; omega)
      rw [this] at hy ⊢; exact ⟨hy, rfl⟩)]
  have hK : 2 ^ (K + 1) = 2 * 2 ^ K := by ring
  refine card_nbij' (fun y' => qOf y')
    (fun q' => ⟨2 * q'.val + (st q' - 2), by have := q'.2; have := hst q'; omega⟩) ?_ ?_ ?_ ?_
  · intro y' hy'
    simp only [coe_filter, mem_univ, true_and, Set.mem_ofPred_eq] at hy' ⊢
    obtain ⟨h1, h2, h3⟩ := hy'
    unfold holdI at h3
    refine ⟨?_, ?_⟩
    · exact Fin.le_iff_val_le_val.2 (by
        have := Fin.le_iff_val_le_val.1 h2; simp only [qOf]; omega)
    · unfold held
      rcases Nat.lt_or_ge (tOf y').val 1 with h | h
      · left; have ht : tOf y' = 0 := Fin.ext (by omega)
        rw [ht] at h1 h3; exact ⟨h3, h1⟩
      · right; have ht : tOf y' = 1 := Fin.ext (by have := (tOf y').2; omega)
        rw [ht] at h1 h3; exact ⟨h3, h1⟩
  · intro q' hq'
    simp only [coe_filter, mem_univ, true_and, Set.mem_ofPred_eq] at hq' ⊢
    obtain ⟨h1, h2⟩ := hq'
    set y' : Fin (2 ^ (K + 1)) := ⟨2 * q'.val + (st q' - 2), by have := q'.2; have := hst q'; omega⟩
    have hs := hst q'
    have hst2 : 2 ≤ st q' := by unfold held at h2; omega
    have hq : qOf y' = q' := Fin.ext (by simp only [qOf, y']; omega)
    have ht : (tOf y').val = st q' - 2 := by simp only [tOf, y']; omega
    rw [hq]
    unfold holdI at hy
    refine ⟨?_, ?_, ?_⟩
    · unfold held at h2
      rcases h2 with ⟨a, b⟩ | ⟨a, b⟩
      · have : tOf y' = 0 := Fin.ext (by omega)
        rw [this]; exact b
      · have : tOf y' = 1 := Fin.ext (by omega)
        rw [this]; exact b
    · have hle := Fin.le_iff_val_le_val.1 h1
      apply Fin.le_iff_val_le_val.2
      show 2 * q'.val + (st q' - 2) ≤ y.val
      by_cases hqq : q' = qOf y
      · rw [hqq, hy]; simp only [qOf, tOf]; omega
      · have : q'.val < (qOf y).val := lt_of_le_of_ne hle (fun e => hqq (Fin.ext e))
        simp only [qOf] at this; omega
    · unfold holdI; rw [hq, ht]; omega
  · intro y' hy'
    simp only [coe_filter, mem_univ, true_and, Set.mem_ofPred_eq] at hy'
    obtain ⟨_, _, h3⟩ := hy'
    unfold holdI at h3
    apply Fin.ext; simp only; rw [h3]; simp only [qOf, tOf]; omega
  · intro q' hq'
    simp only [coe_filter, mem_univ, true_and, Set.mem_ofPred_eq] at hq'
    have := hst q'
    apply Fin.ext; simp only [qOf]; omega
theorem act_cnt (st : Fin (2 ^ K) → ℕ) (q : Fin (2 ^ K)) (y : Fin (2 ^ (K + 1))) (hy : y.val = 2 * q.val)
    (hq : st q = 1) :
    (univ.filter fun y' : Fin (2 ^ (K + 1)) => y' ≤ y ∧ (y'.val % 2 = 0 ∧ st (qOf y') = 1)).card =
      rk (fun q' => st q' = 1) q + 1 := by
  classical
  rw [← card_le_rk _ _ hq]
  have hK : 2 ^ (K + 1) = 2 * 2 ^ K := by ring
  refine card_nbij' (fun y' => qOf y') (fun q' => ⟨2 * q'.val, by have := q'.2; omega⟩) ?_ ?_ ?_ ?_
  · intro y' hy'
    simp only [coe_filter, mem_univ, true_and, Set.mem_ofPred_eq] at hy' ⊢
    obtain ⟨h1, h2, h3⟩ := hy'
    refine ⟨Fin.le_iff_val_le_val.2 ?_, h3⟩
    have := Fin.le_iff_val_le_val.1 h1; simp only [qOf]; omega
  · intro q' hq'
    simp only [coe_filter, mem_univ, true_and, Set.mem_ofPred_eq] at hq' ⊢
    obtain ⟨h1, h2⟩ := hq'
    have hqq : qOf (K := K) ⟨2 * q'.val, by have := q'.2; omega⟩ = q' := Fin.ext (by simp only [qOf]; omega)
    refine ⟨Fin.le_iff_val_le_val.2 ?_, by simp, by rw [hqq]; exact h2⟩
    have := Fin.le_iff_val_le_val.1 h1; simp only; omega
  · intro y' hy'
    simp only [coe_filter, mem_univ, true_and, Set.mem_ofPred_eq] at hy'
    apply Fin.ext; simp only [qOf]; omega
  · intro q' _; apply Fin.ext; simp only [qOf]; omega
theorem pairW (β : ℕ) (hβ1 : 1 ≤ β) (hβK : β ≤ K + 1) (v : Fin (2 ^ (K + 1)) → ℕ)
    (x : Fin (2 ^ (K + 1))) :
    ∃ rr, x.val % 2 ^ β = rr ∧ rr % 2 = x.val % 2 ∧ wd (2 ^ β) v (x.val / 2 ^ β) rr = v x ∧
      (∀ h : x.val - x.val % 2 < 2 ^ (K + 1),
        wd (2 ^ β) v (x.val / 2 ^ β) (rr - rr % 2) = v ⟨x.val - x.val % 2, h⟩) ∧
      (∀ h : x.val - x.val % 2 + 1 < 2 ^ (K + 1),
        wd (2 ^ β) v (x.val / 2 ^ β) (rr - rr % 2 + 1) = v ⟨x.val - x.val % 2 + 1, h⟩) := by
  set B := 2 ^ β with hBdef
  have hB2 : 2 ∣ B := by rw [hBdef]; exact dvd_pow_self 2 (by omega)
  have hBpos : 0 < B := Nat.two_pow_pos β
  have hNB : B ∣ 2 ^ (K + 1) := by rw [hBdef]; exact Nat.pow_dvd_pow 2 hβK
  have hwd : ∀ j, j < B → ∀ (hj : x.val / B * B + j < 2 ^ (K + 1)),
      wd B v (x.val / B) j = v ⟨x.val / B * B + j, hj⟩ := by
    intro j hj hj'; unfold wd; rw [dif_pos ⟨hj, hj'⟩]
  have hdm := Nat.div_add_mod' x.val B
  have hmod2 : x.val % B % 2 = x.val % 2 := Nat.mod_mod_of_dvd _ hB2
  have hmB := Nat.mod_lt x.val hBpos
  have hev : (x.val / B * B) % 2 = 0 := Nat.mod_eq_zero_of_dvd (Dvd.dvd.mul_left hB2 _)
  have hBev : B % 2 = 0 := Nat.mod_eq_zero_of_dvd hB2
  have hNx := x.2
  have hlast : x.val / B * B + B ≤ 2 ^ (K + 1) := by
    obtain ⟨m, hm'⟩ := hNB
    have hNx' : x.val < m * B := by rw [Nat.mul_comm, ← hm']; exact x.2
    have h1 : x.val / B < m := (Nat.div_lt_iff_lt_mul hBpos).2 hNx'
    have := Nat.mul_le_mul_right B (Nat.succ_le_of_lt h1)
    rw [Nat.succ_mul] at this
    calc x.val / B * B + B ≤ m * B := this
      _ = 2 ^ (K + 1) := by rw [Nat.mul_comm, ← hm']
  refine ⟨x.val % B, rfl, hmod2, ?_, ?_, ?_⟩
  · rw [hwd _ hmB (by omega)]; congr 1; exact Fin.ext hdm
  · intro h
    generalize hA : x.val / B * B = A at hdm hev hlast hwd
    generalize hr : x.val % B = rr at hdm hmod2 hmB
    rw [hwd _ (by omega) (by omega)]; congr 1; apply Fin.ext; simp only; omega
  · intro h
    generalize hA : x.val / B * B = A at hdm hev hlast hwd
    generalize hr : x.val % B = rr at hdm hmod2 hmB
    rw [hwd _ (by omega) (by omega)]; congr 1; apply Fin.ext; simp only; omega
def actH (f : ℕ → ℕ) : Bool := decide (f 2 = 2 + f 0 % 2)
def actS (f : ℕ → ℕ) : Bool := decide (f 0 % 2 = 0 ∧ f 2 = 1)
noncomputable def tgtQ (S0 : ℕ) (bn : Fin (2 ^ K) → Fin 2 → ℕ) (st : Fin (2 ^ K) → ℕ) (q : Fin (2 ^ K)) : ℕ :=
  if st q = 2 then 3 * bn q 0 + rk (fun q' => held bn st q' (bn q 0)) q
  else if st q = 3 then 3 * bn q 1 + rk (fun q' => held bn st q' (bn q 1)) q
  else if st q = 1 then S0 + rk (fun q' => st q' = 1) q else 0
noncomputable def recT (S0 : ℕ) (bn : Fin (2 ^ K) → Fin 2 → ℕ) (P st : Fin (2 ^ K) → ℕ)
    (x : Fin (2 ^ (K + 1))) : ℕ → ℕ :=
  if x.val % 2 = 0 then mk6 x.val 0 (st (qOf x)) (tgtQ S0 bn st (qOf x)) 0 (P (qOf x))
  else mk6 x.val 0 4 (qOf x).val 0 0
def tgtE (S0 : ℕ) (a b : ℕ → ℕ) : ℕ :=
  if a 2 = 2 then 3 * a 1 + a 3 - 1 else if a 2 = 3 then 3 * b 1 + b 3 - 1
  else if a 2 = 1 then S0 + a 4 - 1 else 0
def tgtF (z S0 : ℕ) (f : ℕ → ℕ) (r : ℕ) : ℕ :=
  if r % 2 = 1 then pk z 6 (mk6 (ent z (f r) 0) 0 4 (ent z (f r) 0 / 2) 0 0)
  else pk z 6 (mk6 (ent z (f (r - r % 2)) 0) 0 (ent z (f (r - r % 2)) 2)
    (tgtE S0 (ent z (f (r - r % 2))) (ent z (f (r - r % 2 + 1)))) 0 (ent z (f (r - r % 2)) 5))
noncomputable def rankC (z β K base sc : ℕ) (hsc : ∀ u, sc ≠ base + u) (S0 : ℕ) : Circuit (Word w) :=
  gcC z β (K + 1) base sc hsc (kk1 z) actH 3 ++ gcC z β (K + 1) base sc hsc (fun f => f 0) actS 4 ++
    lmapC (z * 8) (2 ^ β) sc base hsc (tgtF z S0) (2 ^ (K + 1 - β))
theorem rank_wr (z β base sc : ℕ) (hsc : ∀ u, sc ≠ base + u) (S0 : ℕ) (hβ1 : 1 ≤ β) (hβK : β ≤ K + 1)
    (hbw : z * 8 * 2 ^ β ≤ w) (hKz : 2 ^ (K + 1) < 2 ^ z)
    (bn : Fin (2 ^ K) → Fin 2 → ℕ) (P st : Fin (2 ^ K) → ℕ) (hbn : ∀ q t, bn q t < 2 ^ z)
    (hP : ∀ q, P q < 2 ^ z) (hst : ∀ q, st q ≤ 3)
    (mem : ℕ → Word w) (hm : mem sc = Word.zero w) :
    runD (rankC (w := w) z β K base sc hsc S0)
      (wrF (z * 8) (2 ^ β) base (2 ^ (K + 1)) (fun x => pk z 6 (recR bn P st x)) mem) =
    wrF (z * 8) (2 ^ β) base (2 ^ (K + 1)) (fun x => pk z 6 (recT S0 bn P st x)) mem := by
  classical
  have hzK : K + 1 < z := (Nat.pow_lt_pow_iff_right (by norm_num)).1 hKz
  have hZ4 : 4 ≤ 2 ^ z := by
    calc 4 = 2 ^ 2 := rfl
      _ ≤ 2 ^ z := Nat.pow_le_pow_right (by norm_num) (by omega)
  have hcardZ : ∀ (S : Finset (Fin (2 ^ (K + 1)))), S.card < 2 ^ z := fun S =>
    lt_of_le_of_lt (le_trans (card_le_univ S) (by simp)) hKz
  have hrZ0 : ∀ x i, recR bn P st x i < 2 ^ z := fun x i =>
    mk6_lt z _ _ _ _ _ _ (lt_trans x.2 hKz) (hbn _ _) (by have := hst (qOf x); omega)
      (Nat.two_pow_pos z) (Nat.two_pow_pos z) (hP _) i
  have hkk1 : ∀ f f' : ℕ → ℕ, (∀ i < 6, f i = f' i) → kk1 z f = kk1 z f' := fun f f' h => by
    unfold kk1; rw [h 0 (by norm_num), h 1 (by norm_num)]
  have hkk0 : ∀ f f' : ℕ → ℕ, (∀ i < 6, f i = f' i) → (fun f => f 0) f = (fun f => f 0) f' :=
    fun f f' h => h 0 (by norm_num)
  have hactH : ∀ f f' : ℕ → ℕ, (∀ i < 6, f i = f' i) → actH f = actH f' := fun f f' h => by
    unfold actH; rw [h 2 (by norm_num), h 0 (by norm_num)]
  have hactS : ∀ f f' : ℕ → ℕ, (∀ i < 6, f i = f' i) → actS f = actS f' := fun f f' h => by
    unfold actS; rw [h 2 (by norm_num), h 0 (by norm_num)]
  set bin : Fin (2 ^ (K + 1)) → ℕ := fun y => bn (qOf y) (tOf y) with hbin
  set r0 := recR bn P st with hr0
  set c : Fin (2 ^ (K + 1)) → ℕ := fun x => cntG z (kk1 z) actH r0 x with hc
  have s1 := gc_wr z β (K + 1) base sc hsc (kk1 z) actH 3 (by norm_num) (by norm_num) hβK hbw hKz
    r0 (fun x => rfl) hrZ0 hkk1 hactH
    (fun x => by
      show bn _ _ * 2 ^ z + x.val < 2 ^ z * 2 ^ z
      have := lt_trans x.2 hKz
      have : bn (qOf x) (tOf x) * 2 ^ z + 2 ^ z ≤ 2 ^ z * 2 ^ z := by
        have := Nat.mul_le_mul_right (2 ^ z) (Nat.succ_le_of_lt (hbn (qOf x) (tOf x)))
        rw [Nat.succ_mul] at this; exact this
      omega)
    (fun x y h => by
      have h' : bn (qOf x) (tOf x) * 2 ^ z + x.val = bn (qOf y) (tOf y) * 2 ^ z + y.val := h
      have e := congrArg (· % 2 ^ z) h'
      simp only [Nat.mul_comm _ (2 ^ z), Nat.mul_add_mod, Nat.mod_eq_of_lt (lt_trans x.2 hKz),
        Nat.mod_eq_of_lt (lt_trans y.2 hKz)] at e
      exact Fin.ext e) mem hm
  set r1 : Fin (2 ^ (K + 1)) → ℕ → ℕ := fun x => Function.update (r0 x) 3 (c x) with hr1
  have hr1Z : ∀ x i, r1 x i < 2 ^ z := fun x i => by
    simp only [hr1]
    by_cases hi : i = 3
    · subst hi; simp only [Function.update_self]; exact hcardZ _
    · rw [Function.update_of_ne hi]; exact hrZ0 x i
  set d : Fin (2 ^ (K + 1)) → ℕ := fun x => cntG z (fun f => f 0) actS r1 x with hd
  have s2 := gc_wr z β (K + 1) base sc hsc (fun f => f 0) actS 4 (by norm_num) (by norm_num) hβK hbw hKz
    r1 (fun x => rfl) hr1Z hkk0 hactS
    (fun x => by
      show x.val < 2 ^ z * 2 ^ z
      have := lt_trans x.2 hKz
      have : 2 ^ z ≤ 2 ^ z * 2 ^ z := Nat.le_mul_of_pos_left _ (Nat.two_pow_pos z)
      omega)
    (fun x y h => Fin.ext h) mem hm
  set r2 : Fin (2 ^ (K + 1)) → ℕ → ℕ := fun x => Function.update (r1 x) 4 (d x) with hr2
  have hr2Z : ∀ x i, r2 x i < 2 ^ z := fun x i => by
    simp only [hr2]
    by_cases hi : i = 4
    · subst hi; simp only [Function.update_self]; exact hcardZ _
    · rw [Function.update_of_ne hi]; exact hr1Z x i
  have hN : 2 ^ (K + 1) = 2 ^ (K + 1 - β) * 2 ^ β := by rw [← pow_add]; congr 1; omega
  have s3 := lmap_wr (z * 8) (2 ^ β) sc base (2 ^ (K + 1)) (2 ^ (K + 1 - β)) hsc (tgtF z S0)
    (Nat.two_pow_pos β) hbw hN (fun x => pk z 6 (r2 x))
    (fun x => lt_of_lt_of_le (pk_lt z 6 _) (Nat.pow_le_pow_right (by norm_num) (by omega)))
    (fun f r => by
      unfold tgtF; split_ifs <;>
      exact lt_of_lt_of_le (pk_lt z 6 _) (Nat.pow_le_pow_right (by norm_num) (by omega))) mem hm
  unfold rankC
  rw [runD_append, runD_append, s1]
  simp only [← hc]
  rw [s2, s3]
  congr 1; funext x
  have f0 : ∀ y, r2 y 0 = y.val := fun y => by simp [hr2, hr1]; rfl
  have f1 : ∀ y, r2 y 1 = bin y := fun y => by simp [hr2, hr1]; rfl
  have f2 : ∀ y, r2 y 2 = st (qOf y) := fun y => by simp [hr2, hr1]; rfl
  have f3 : ∀ y, r2 y 3 = c y := fun y => by simp [hr2, hr1]
  have f4 : ∀ y, r2 y 4 = d y := fun y => by simp [hr2]
  have f5 : ∀ y, r2 y 5 = P (qOf y) := fun y => by simp [hr2, hr1]; rfl
  have hdec : ∀ y, ∀ i < 6, ent z (pk z 6 (r2 y)) i = r2 y i := fun y i hi => by
    rw [ent_pk6 z _ i hi, Nat.mod_eq_of_lt (hr2Z y i)]
  have hdec' : ∀ y, ent z (pk z 6 (r2 y)) = fun i => if i < 6 then r2 y i else ent z (pk z 6 (r2 y)) i := by
    intro y; funext i; split_ifs with hi
    · exact hdec y i hi
    · rfl
  have hcx : ∀ y, holdI st y → c y = rk (fun q' => held bn st q' (bin y)) (qOf y) + 1 := by
    intro y hy
    simp only [hc]
    rw [cnt_kk1g z r0 bin actH (holdI st) hKz.le (fun _ => rfl) (fun _ => rfl)
      (fun y => by simp only [actH, hr0, recR_0, recR_2, decide_eq_true_eq, holdI, tOf])]
    exact held_cnt bn st hst y hy
  have hdx : ∀ y : Fin (2 ^ (K + 1)), y.val % 2 = 0 → st (qOf y) = 1 →
      d y = rk (fun q' => st q' = 1) (qOf y) + 1 := by
    intro y hy hs
    simp only [hd]
    rw [cnt_kk0 z r1 actS (fun y' => y'.val % 2 = 0 ∧ st (qOf y') = 1) hKz.le (fun _ => by simp [hr1]; rfl)
      (fun y => by simp only [actS, hr1, Function.update_of_ne (show (0 : ℕ) ≠ 3 by norm_num),
        Function.update_of_ne (show (2 : ℕ) ≠ 3 by norm_num), hr0, recR_0, recR_2, decide_eq_true_eq])]
    exact act_cnt st (qOf y) y (by simp only [qOf]; omega) hs
  obtain ⟨rr, hrr, hrr2, e0, e1, e2⟩ := pairW β hβ1 hβK (fun x => pk z 6 (r2 x)) x
  show tgtF z S0 (wd (2 ^ β) (fun x => pk z 6 (r2 x)) (x.val / 2 ^ β)) (x.val % 2 ^ β) = _
  rw [hrr]
  unfold tgtF
  have hK : 2 ^ (K + 1) = 2 * 2 ^ K := by ring
  by_cases hx : x.val % 2 = 1
  · rw [if_pos (by omega), e0, hdec x 0 (by norm_num), f0]
    unfold recT; rw [if_neg (by omega)]
    rfl
  · have hx0 : x.val % 2 = 0 := by omega
    rw [if_neg (by omega)]
    have hy1 : x.val - x.val % 2 + 1 < 2 ^ (K + 1) := by have := x.2; omega
    rw [e1 (by omega), e2 hy1]
    have hxx : (⟨x.val - x.val % 2, by omega⟩ : Fin (2 ^ (K + 1))) = x := Fin.ext (by simp only; omega)
    rw [hxx]
    set y1 : Fin (2 ^ (K + 1)) := ⟨x.val - x.val % 2 + 1, hy1⟩
    have hq1 : qOf y1 = qOf x := Fin.ext (by simp only [qOf, y1]; omega)
    have ht1 : tOf y1 = 1 := Fin.ext (by simp only [tOf, y1]; omega)
    have ht0 : tOf x = 0 := Fin.ext (by simp only [tOf]; omega)
    unfold recT; rw [if_pos hx0]
    congr 1
    rw [hdec x 0 (by norm_num), hdec x 2 (by norm_num), hdec x 5 (by norm_num), f0, f2, f5]
    congr 1
    unfold tgtE tgtQ
    rw [hdec x 2 (by norm_num), f2]
    by_cases h2 : st (qOf x) = 2
    · rw [if_pos h2, if_pos h2, hdec x 1 (by norm_num), hdec x 3 (by norm_num), f1, f3,
        hcx x (by unfold holdI; rw [ht0]; simp [h2])]
      simp only [hbin, ht0]; omega
    · rw [if_neg h2, if_neg h2]
      by_cases h3 : st (qOf x) = 3
      · rw [if_pos h3, if_pos h3, hdec y1 1 (by norm_num), hdec y1 3 (by norm_num), f1, f3,
          hcx y1 (by unfold holdI; rw [ht1, hq1]; simp [h3])]
        simp only [hbin, ht1, hq1]; omega
      · rw [if_neg h3, if_neg h3]
        by_cases h1 : st (qOf x) = 1
        · rw [if_pos h1, if_pos h1, hdec x 4 (by norm_num), f4, hdx x hx0 h1]; omega
        · rw [if_neg h1, if_neg h1]
end SmallX.PRank
end
section
set_option autoImplicit false
namespace SmallX.PSP
open OblivCircuit OptCompactLib SmallX.Pack SmallX.PORP SmallX.PSort SmallX.PScan SmallX.PGC Finset
variable {w : ℕ}
theorem smono_ge {N : ℕ} (f : Fin N → ℕ) (hf : StrictMono f) : ∀ p : Fin N, p.val ≤ f p := by
  intro p
  induction' hp : p.val with k ih generalizing p
  · omega
  · have hk : k < N := by omega
    have := hf (show (⟨k, hk⟩ : Fin N) < p from Fin.lt_iff_val_lt_val.2 (by simp; omega))
    have := ih ⟨k, hk⟩ rfl
    omega
theorem smono_prefix {N : ℕ} (f : Fin N → ℕ) (hf : StrictMono f) (m : ℕ)
    (hm : ∀ k < m, ∃ p, f p = k) : ∀ p : Fin N, p.val < m → f p = p.val := by
  intro p hp
  refine le_antisymm ?_ (smono_ge f hf p)
  by_contra hc
  push_neg at hc
  have hinj : ∀ k ≤ p.val, ∃ p' : Fin N, p'.val < p.val ∧ f p' = k := by
    intro k hk
    obtain ⟨p', hp'⟩ := hm k (by omega)
    refine ⟨p', ?_, hp'⟩
    by_contra h; push_neg at h
    rcases lt_or_eq_of_le (Fin.le_iff_val_le_val.2 h) with h1 | h1
    · have := hf h1; omega
    · subst h1; omega
  choose g hg1 hg2 using hinj
  have hgi : ∀ k₁ (h₁ : k₁ ≤ p.val) k₂ (h₂ : k₂ ≤ p.val), g k₁ h₁ = g k₂ h₂ → k₁ = k₂ := by
    intro k₁ h₁ k₂ h₂ he; rw [← hg2 k₁ h₁, ← hg2 k₂ h₂, he]
  have : (range (p.val + 1)).card ≤ (univ.filter fun p' : Fin N => p'.val < p.val).card := by
    refine card_le_card_of_injOn (fun k => if h : k ≤ p.val then g k h else p) ?_ ?_
    · intro k hk
      simp only [coe_range, Set.mem_Iio] at hk
      simp only [coe_filter, mem_univ, true_and, Set.mem_ofPred_eq]
      rw [dif_pos (by omega)]; exact hg1 k _
    · intro k₁ hk₁ k₂ hk₂ he
      simp only [coe_range, Set.mem_Iio] at hk₁ hk₂
      simp only at he
      rw [dif_pos (by omega), dif_pos (by omega)] at he
      exact hgi _ _ _ _ he
  have h2 : (univ.filter fun p' : Fin N => p'.val < p.val).card ≤ p.val := by
    calc (univ.filter fun p' : Fin N => p'.val < p.val).card
        ≤ ((range p.val).attach.image fun k => (⟨k.1, by have := mem_range.1 k.2; omega⟩ : Fin N)).card := by
          apply card_le_card; intro p' hp'
          simp only [mem_filter, mem_univ, true_and] at hp'
          simp only [mem_image, mem_attach, true_and, Subtype.exists, mem_range]
          exact ⟨p'.val, hp', rfl⟩
      _ ≤ (range p.val).attach.card := card_image_le
      _ = p.val := by simp
  rw [card_range] at this; omega
noncomputable def soC (z β K base : ℕ) (kk : (ℕ → ℕ) → ℕ) : Circuit (Word w) :=
  mapC (z * 8) (2 ^ β) base (fun _ x => kenc z (kk (ent z x)) (ent z x)) (2 ^ (K - β)) ++
  psortC (z * 8) β K base ++
  mapC (z * 8) (2 ^ β) base (fun _ x => pk z 6 (ent z x)) (2 ^ (K - β))
theorem so_wr (z β K base : ℕ) (kk : (ℕ → ℕ) → ℕ) (hβK : β ≤ K) (hbw : z * 8 * 2 ^ β ≤ w)
    (r : Fin (2 ^ K) → ℕ → ℕ) (hrZ : ∀ x i, r x i < 2 ^ z)
    (hkk : ∀ f f', (∀ i < 6, f i = f' i) → kk f = kk f')
    (hkZ : ∀ x, kk (r x) < 2 ^ z * 2 ^ z) (hki : ∀ x y, kk (r x) = kk (r y) → x = y)
    (mem : ℕ → Word w) :
    ∃ σ : Equiv.Perm (Fin (2 ^ K)), StrictMono (fun p => kk (r (σ p))) ∧
      runD (soC (w := w) z β K base kk) (wrF (z * 8) (2 ^ β) base (2 ^ K) (fun x => pk z 6 (r x)) mem) =
      wrF (z * 8) (2 ^ β) base (2 ^ K) (fun p => pk z 6 (r (σ p))) mem := by
  have hB : 0 < 2 ^ β := Nat.two_pow_pos β
  have hN : 2 ^ K = 2 ^ (K - β) * 2 ^ β := by rw [← pow_add]; congr 1; omega
  have hlt8 : ∀ t, t < 2 ^ (z * 6) → t < 2 ^ (z * 8) := fun t ht =>
    lt_of_lt_of_le ht (Nat.pow_le_pow_right (by norm_num) (by omega))
  have hdec : ∀ x, ∀ i < 6, ent z (pk z 6 (r x)) i = r x i := fun x i hi => by
    rw [ent_pk6 z _ i hi, Nat.mod_eq_of_lt (hrZ x i)]
  set v1 : Fin (2 ^ K) → ℕ := fun x => kenc z (kk (r x)) (r x) with hv1
  have hv1e : ∀ x, v1 x = kk (r x) * 2 ^ (z * 6) + pk z 6 (r x) := fun x => kenc_eq z _ _ (hkZ x)
  have hv1d : ∀ x, v1 x / 2 ^ (z * 6) = kk (r x) := fun x => by
    rw [hv1e]; exact div_lex _ _ _ (pk6_lt z _)
  have hinj1 : Function.Injective v1 := fun x y h => hki x y (by rw [← hv1d x, ← hv1d y, h])
  have s1 : runD (mapC (z * 8) (2 ^ β) base (fun _ x => kenc z (kk (ent z x)) (ent z x)) (2 ^ (K - β)))
      (wrF (z * 8) (2 ^ β) base (2 ^ K) (fun x => pk z 6 (r x)) mem) =
      wrF (z * 8) (2 ^ β) base (2 ^ K) v1 mem := by
    rw [map_wr _ _ base _ _ hB hbw hN _ _ (fun x => hlt8 _ (pk6_lt z _)) mem]
    congr 1; funext x
    show kenc z (kk (ent z (pk z 6 (r x)))) (ent z (pk z 6 (r x))) = kenc z (kk (r x)) (r x)
    rw [hkk _ (r x) (hdec x)]; exact kenc_congr z _ _ _ (hdec x)
  obtain ⟨σ, hσ, hmono⟩ := sort_spec K v1 hinj1
  refine ⟨σ, ?_, ?_⟩
  · intro p q hpq
    have h1 := hmono hpq
    rw [hσ] at h1
    simp only [Function.comp] at h1
    have h2 := Nat.div_le_div_right (c := 2 ^ (z * 6)) h1.le
    rw [hv1d, hv1d] at h2
    refine lt_of_le_of_ne h2 (fun he => ?_)
    rw [hki _ _ he] at h1; exact lt_irrefl _ h1
  · unfold soC
    rw [runD_append, runD_append, s1, wr_psort (z * 8) β K base hbw v1 (fun x => kenc_lt z _ _) mem, hσ,
      map_wr _ _ base _ _ hB hbw hN _ (v1 ∘ σ) (fun p => kenc_lt z _ _) mem]
    congr 1; funext p
    simp only [Function.comp]
    apply pk6_congr; intro i hi
    rw [ent_kenc z _ _ i hi, Nat.mod_eq_of_lt (hrZ _ i)]
noncomputable def spC (z β K base : ℕ) (kk : (ℕ → ℕ) → ℕ) (mid : Circuit (Word w)) : Circuit (Word w) :=
  mapC (z * 8) (2 ^ β) base (fun _ x => kenc z (kk (ent z x)) (ent z x)) (2 ^ (K - β)) ++
  psortC (z * 8) β K base ++ mid ++ psortC (z * 8) β K base ++
  mapC (z * 8) (2 ^ β) base (fun _ x => pk z 6 (ent z x)) (2 ^ (K - β))
theorem sp_wr (z β K base : ℕ) (kk : (ℕ → ℕ) → ℕ) (mid : Circuit (Word w)) (hβK : β ≤ K)
    (hbw : z * 8 * 2 ^ β ≤ w) (hKz : 2 ^ K < 2 ^ z)
    (r : Fin (2 ^ K) → ℕ → ℕ) (hr0 : ∀ x, r x 0 = x.val) (hrZ : ∀ x i, r x i < 2 ^ z)
    (hkk : ∀ f f', (∀ i < 6, f i = f' i) → kk f = kk f')
    (hkZ : ∀ x, kk (r x) < 2 ^ z * 2 ^ z) (hki : ∀ x y, kk (r x) = kk (r y) → x = y)
    (mem : ℕ → Word w) (Φ : (Fin (2 ^ K) → ℕ) → Fin (2 ^ K) → ℕ)
    (hmid : ∀ u : Fin (2 ^ K) → ℕ, (∀ p, u p < 2 ^ (z * 8)) →
      runD mid (wrF (z * 8) (2 ^ β) base (2 ^ K) u mem) = wrF (z * 8) (2 ^ β) base (2 ^ K) (Φ u) mem)
    (Ψ : Equiv.Perm (Fin (2 ^ K)) → Fin (2 ^ K) → ℕ → ℕ) (hΨZ : ∀ σ p i, Ψ σ p i < 2 ^ z)
    (hΦ : ∀ σ : Equiv.Perm (Fin (2 ^ K)), StrictMono (fun p => kenc z (kk (r (σ p))) (r (σ p))) →
      ∀ p, Φ (fun p => kenc z (kk (r (σ p))) (r (σ p))) p = kenc z ((σ p).val * 2 ^ z) (Ψ σ p)) :
    ∃ σ : Equiv.Perm (Fin (2 ^ K)), StrictMono (fun p => kenc z (kk (r (σ p))) (r (σ p))) ∧
      runD (spC (w := w) z β K base kk mid)
        (wrF (z * 8) (2 ^ β) base (2 ^ K) (fun x => pk z 6 (r x)) mem) =
      wrF (z * 8) (2 ^ β) base (2 ^ K) (fun x => pk z 6 (Ψ σ (σ.symm x))) mem := by
  have hB : 0 < 2 ^ β := Nat.two_pow_pos β
  have hN : 2 ^ K = 2 ^ (K - β) * 2 ^ β := by rw [← pow_add]; congr 1; omega
  have hlt8 : ∀ t, t < 2 ^ (z * 6) → t < 2 ^ (z * 8) := fun t ht =>
    lt_of_lt_of_le ht (Nat.pow_le_pow_right (by norm_num) (by omega))
  have hdec : ∀ x, ∀ i < 6, ent z (pk z 6 (r x)) i = r x i := fun x i hi => by
    rw [ent_pk6 z _ i hi, Nat.mod_eq_of_lt (hrZ x i)]
  set v1 : Fin (2 ^ K) → ℕ := fun x => kenc z (kk (r x)) (r x) with hv1
  have hv1e : ∀ x, v1 x = kk (r x) * 2 ^ (z * 6) + pk z 6 (r x) := fun x => kenc_eq z _ _ (hkZ x)
  have hv1d : ∀ x, v1 x / 2 ^ (z * 6) = kk (r x) := fun x => by
    rw [hv1e]; exact div_lex _ _ _ (pk6_lt z _)
  have hinj1 : Function.Injective v1 := fun x y h => hki x y (by rw [← hv1d x, ← hv1d y, h])
  have s1 : runD (mapC (z * 8) (2 ^ β) base (fun _ x => kenc z (kk (ent z x)) (ent z x)) (2 ^ (K - β)))
      (wrF (z * 8) (2 ^ β) base (2 ^ K) (fun x => pk z 6 (r x)) mem) =
      wrF (z * 8) (2 ^ β) base (2 ^ K) v1 mem := by
    rw [map_wr _ _ base _ _ hB hbw hN _ _ (fun x => hlt8 _ (pk6_lt z _)) mem]
    congr 1; funext x
    show kenc z (kk (ent z (pk z 6 (r x)))) (ent z (pk z 6 (r x))) = kenc z (kk (r x)) (r x)
    rw [hkk _ (r x) (hdec x)]; exact kenc_congr z _ _ _ (hdec x)
  obtain ⟨σ, hσ, hmono⟩ := sort_spec K v1 hinj1
  have hsm : StrictMono (fun p => kenc z (kk (r (σ p))) (r (σ p))) := by
    have : (fun p => kenc z (kk (r (σ p))) (r (σ p))) = (bitonicSort K).exec v1 := by rw [hσ]; rfl
    rw [this]; exact hmono
  refine ⟨σ, hsm, ?_⟩
  set out : Fin (2 ^ K) → ℕ := fun p => kenc z ((σ p).val * 2 ^ z) (Ψ σ p) with hout
  have hkey : ∀ p : Fin (2 ^ K), (σ p).val * 2 ^ z < 2 ^ z * 2 ^ z := fun p =>
    (Nat.mul_lt_mul_right (Nat.two_pow_pos z)).2 (lt_trans (σ p).2 hKz)
  have houtd : ∀ p, out p / 2 ^ (z * 6) / 2 ^ z = (σ p).val := by
    intro p
    simp only [hout]
    rw [kenc_eq z _ _ (hkey p), div_lex _ _ _ (pk6_lt z _)]
    exact Nat.mul_div_cancel _ (Nat.two_pow_pos z)
  have hinj2 : Function.Injective out := fun p q h =>
    σ.injective (Fin.ext (by rw [← houtd p, ← houtd q, h]))
  have s3 : runD mid (wrF (z * 8) (2 ^ β) base (2 ^ K) ((bitonicSort K).exec v1) mem) =
      wrF (z * 8) (2 ^ β) base (2 ^ K) out mem := by
    rw [hmid _ (fun p => by rw [hσ]; exact kenc_lt z _ _)]
    congr 1; funext p
    rw [hσ]; exact hΦ σ hsm p
  obtain ⟨σ2, hσ2, hmono2⟩ := sort_spec K out hinj2
  have hσσ : ∀ x, σ (σ2 x) = x := by
    refine fin_strictMono_id (fun x => σ (σ2 x)) ?_
    intro x y hxy
    have h1 := hmono2 hxy
    rw [hσ2] at h1
    simp only [Function.comp] at h1
    have h2 := Nat.div_le_div_right (c := 2 ^ z) (Nat.div_le_div_right (c := 2 ^ (z * 6)) h1.le)
    rw [houtd, houtd] at h2
    refine lt_of_le_of_ne (Fin.le_iff_val_le_val.2 h2) ?_
    intro he; rw [σ.injective he] at h1; exact lt_irrefl _ h1
  have hσ2s : ∀ x, σ2 x = σ.symm x := fun x => by rw [← hσσ x, Equiv.symm_apply_apply, hσσ]
  unfold spC
  rw [runD_append, runD_append, runD_append, runD_append, s1,
    wr_psort (z * 8) β K base hbw v1 (fun x => kenc_lt z _ _) mem, s3,
    wr_psort (z * 8) β K base hbw out (fun p => kenc_lt z _ _) mem, hσ2,
    map_wr _ _ base _ _ hB hbw hN _ (out ∘ σ2) (fun p => kenc_lt z _ _) mem]
  congr 1; funext x
  simp only [Function.comp, hout, hσ2s]
  apply pk6_congr; intro i hi
  rw [ent_kenc z _ _ i hi, Nat.mod_eq_of_lt (hΨZ _ _ i)]
end SmallX.PSP
end
section
set_option autoImplicit false
namespace SmallX.PDum
open OblivCircuit OptCompactLib SmallX.Pack SmallX.PORP SmallX.PSort SmallX.PScan SmallX.PGC
open SmallX.PPeel SmallX.PRank SmallX.PSP Finset
open SmallX.PLay (rk)
variable {w : ℕ} {K : ℕ}
theorem update_mk6_1 (a0 a1 a2 a3 a4 a5 c : ℕ) :
    Function.update (mk6 a0 a1 a2 a3 a4 a5) 1 c = mk6 a0 c a2 a3 a4 a5 := by
  funext i; by_cases h : i = 1
  · subst h; simp [mk6]
  · rw [Function.update_of_ne h]; unfold mk6; split_ifs <;> simp_all
theorem update_mk6_4 (a0 a1 a2 a3 a4 a5 c : ℕ) :
    Function.update (mk6 a0 a1 a2 a3 a4 a5) 4 c = mk6 a0 a1 a2 a3 c a5 := by
  funext i; by_cases h : i = 4
  · subst h; simp [mk6]
  · rw [Function.update_of_ne h]; unfold mk6; split_ifs <;> simp_all
variable (st tg P : Fin (2 ^ K) → ℕ)
def occ (s : ℕ) : Prop := ∃ q, st q ≠ 0 ∧ tg q = s
noncomputable instance occDec (s : ℕ) : Decidable (occ st tg s) := Classical.propDecidable _
noncomputable def code (y : Fin (2 ^ (K + 1))) : ℕ :=
  if y.val % 2 = 0 then st (qOf y) else if occ st tg (qOf y).val then 4 else 5
noncomputable def recW (c1 c4 : Fin (2 ^ (K + 1)) → ℕ) (x : Fin (2 ^ (K + 1))) : ℕ → ℕ :=
  if x.val % 2 = 0 then mk6 x.val (c1 x) (code st tg x) (tg (qOf x)) (c4 x) (P (qOf x))
  else mk6 x.val (c1 x) (code st tg x) (qOf x).val (c4 x) 0
def recA (x : Fin (2 ^ (K + 1))) : ℕ → ℕ :=
  if x.val % 2 = 0 then mk6 x.val 0 (st (qOf x)) (tg (qOf x)) 0 (P (qOf x))
  else mk6 x.val 0 4 (qOf x).val 0 0
theorem recT_eq (S0 : ℕ) (bn : Fin (2 ^ K) → Fin 2 → ℕ) (P' st' : Fin (2 ^ K) → ℕ) :
    recT S0 bn P' st' = recA st' (tgtQ S0 bn st') P' := rfl
theorem x_split (x : Fin (2 ^ (K + 1))) : x.val = 2 * (qOf x).val + x.val % 2 := by
  simp only [qOf]; omega
theorem recA_0 (x : Fin (2 ^ (K + 1))) : recA st tg P x 0 = x.val := by
  unfold recA; split_ifs <;> rfl
theorem recA_2 (x : Fin (2 ^ (K + 1))) : recA st tg P x 2 = if x.val % 2 = 0 then st (qOf x) else 4 := by
  unfold recA; split_ifs <;> rfl
theorem recA_3 (x : Fin (2 ^ (K + 1))) :
    recA st tg P x 3 = if x.val % 2 = 0 then tg (qOf x) else (qOf x).val := by
  unfold recA; split_ifs <;> rfl
def kk5 (z K : ℕ) (f : ℕ → ℕ) : ℕ :=
  if f 2 = 4 then f 3 * 2 ^ z + 1 else if f 2 = 0 then (2 ^ K + f 0 / 2) * 2 ^ z else f 3 * 2 ^ z
def act5 (f : ℕ → ℕ) : Bool := decide (f 2 ≠ 0 ∧ f 2 ≠ 4)
def map5 (z : ℕ) : ℕ → ℕ → ℕ := fun _ x =>
  pk z 6 (fun i => if i = 2 then (if ent z x 2 = 4 ∧ ent z x 4 = 0 then 5 else ent z x 2)
    else if i = 4 then 0 else ent z x i)
noncomputable def freeC (z β K base sc : ℕ) (hsc : ∀ u, sc ≠ base + u) : Circuit (Word w) :=
  gcC z β (K + 1) base sc hsc (kk5 z K) act5 4 ++
    mapC (z * 8) (2 ^ β) base (map5 z) (2 ^ (K + 1 - β))
theorem free_wr (z β base sc : ℕ) (hsc : ∀ u, sc ≠ base + u) (hβK : β ≤ K + 1)
    (hbw : z * 8 * 2 ^ β ≤ w) (hKz : 2 ^ (K + 1) < 2 ^ z) (hZ8 : 8 ≤ 2 ^ z)
    (hst : ∀ q, st q ≤ 3) (htgZ : ∀ q, tg q < 2 ^ z) (hP : ∀ q, P q < 2 ^ z)
    (htg : ∀ q, st q ≠ 0 → tg q < 2 ^ K)
    (hreal : ∀ q q', st q ≠ 0 → st q' ≠ 0 → tg q = tg q' → q = q')
    (mem : ℕ → Word w) (hm : mem sc = Word.zero w) :
    runD (freeC (w := w) z β K base sc hsc)
      (wrF (z * 8) (2 ^ β) base (2 ^ (K + 1)) (fun x => pk z 6 (recA st tg P x)) mem) =
    wrF (z * 8) (2 ^ β) base (2 ^ (K + 1))
      (fun x => pk z 6 (recW st tg P (fun _ => 0) (fun _ => 0) x)) mem := by
  classical
  have hK2 : 2 ^ (K + 1) = 2 * 2 ^ K := by ring
  have hzK : K + 1 < z := (Nat.pow_lt_pow_iff_right (by norm_num)).1 hKz
  have hcardZ : ∀ (S : Finset (Fin (2 ^ (K + 1)))), S.card < 2 ^ z := fun S =>
    lt_of_le_of_lt (le_trans (card_le_univ S) (by simp)) hKz
  set r0 := recA st tg P with hr0
  have hqK : ∀ x : Fin (2 ^ (K + 1)), (qOf x).val < 2 ^ K := fun x => (qOf x).2
  have hrZ0 : ∀ x i, r0 x i < 2 ^ z := fun x i => by
    simp only [hr0]; unfold recA
    have := hst (qOf x); have := hqK x
    have : 2 ^ K < 2 ^ z := lt_of_le_of_lt (Nat.pow_le_pow_right (by norm_num) (by omega)) hKz
    split_ifs
    · exact mk6_lt z _ _ _ _ _ _ (lt_trans x.2 hKz) (Nat.two_pow_pos z) (by omega) (htgZ _)
        (Nat.two_pow_pos z) (hP _) i
    · exact mk6_lt z _ _ _ _ _ _ (lt_trans x.2 hKz) (Nat.two_pow_pos z) (by omega) (by omega)
        (Nat.two_pow_pos z) (Nat.two_pow_pos z) i
  have hkk : ∀ f f' : ℕ → ℕ, (∀ i < 6, f i = f' i) → kk5 z K f = kk5 z K f' := fun f f' h => by
    unfold kk5; rw [h 0 (by norm_num), h 2 (by norm_num), h 3 (by norm_num)]
  have hact : ∀ f f' : ℕ → ℕ, (∀ i < 6, f i = f' i) → act5 f = act5 f' := fun f f' h => by
    unfold act5; rw [h 2 (by norm_num)]
  have hkv : ∀ x : Fin (2 ^ (K + 1)), kk5 z K (r0 x) =
      if x.val % 2 = 0 then (if st (qOf x) = 0 then (2 ^ K + (qOf x).val) * 2 ^ z else tg (qOf x) * 2 ^ z)
      else (qOf x).val * 2 ^ z + 1 := by
    intro x
    unfold kk5
    simp only [hr0, recA_2, recA_3, recA_0]
    have := hst (qOf x)
    by_cases hx : x.val % 2 = 0
    · simp only [hx, if_true]
      rw [if_neg (by omega)]
      have : x.val / 2 = (qOf x).val := rfl
      rw [this]
    · rw [if_neg hx, if_neg hx, if_pos rfl, if_neg hx]
  have hZpos := Nat.two_pow_pos z
  have hkZ : ∀ x, kk5 z K (r0 x) < 2 ^ z * 2 ^ z := by
    intro x; rw [hkv]
    have hq := hqK x
    have hsl : ∀ a, a < 2 ^ z → a * 2 ^ z + 2 ^ z ≤ 2 ^ z * 2 ^ z := fun a ha => by
      have := Nat.mul_le_mul_right (2 ^ z) (Nat.succ_le_of_lt ha); rwa [Nat.succ_mul] at this
    split_ifs with h1 h2
    · have := hsl (2 ^ K + (qOf x).val) (by omega); omega
    · have := hsl (tg (qOf x)) (htgZ _); omega
    · have := hsl ((qOf x).val) (by omega); omega
  have hki : ∀ x y, kk5 z K (r0 x) = kk5 z K (r0 y) → x = y := by
    intro x y h
    rw [hkv, hkv] at h
    have hsx := x_split x; have hsy := x_split y
    have hqx := hqK x; have hqy := hqK y
    have hmod : ∀ a b : ℕ, (a * 2 ^ z + b) % 2 ^ z = b % 2 ^ z := fun a b => by
      rw [Nat.add_comm, Nat.add_mul_mod_self_right]
    have hdiv : ∀ a b : ℕ, b < 2 ^ z → (a * 2 ^ z + b) / 2 ^ z = a := fun a b hb => div_lex _ _ _ hb
    have e1 := congrArg (· % 2 ^ z) h
    have e2 := congrArg (· / 2 ^ z) h
    try simp only at e1 e2
    apply Fin.ext
    by_cases hx : x.val % 2 = 0 <;> by_cases hy : y.val % 2 = 0 <;>
      simp only [hx, hy, if_true, if_false] at h e1 e2
    · by_cases ax : st (qOf x) = 0 <;> by_cases ay : st (qOf y) = 0 <;>
        simp only [ax, ay, if_true, if_false] at h e1 e2
      · have := hdiv (2 ^ K + (qOf x).val) 0 hZpos; have := hdiv (2 ^ K + (qOf y).val) 0 hZpos
        simp only [add_zero] at *; omega
      · have h1 := hdiv (2 ^ K + (qOf x).val) 0 hZpos; have h2 := hdiv (tg (qOf y)) 0 hZpos
        simp only [add_zero] at h1 h2; rw [h1, h2] at e2; have := htg _ ay; omega
      · have h1 := hdiv (tg (qOf x)) 0 hZpos; have h2 := hdiv (2 ^ K + (qOf y).val) 0 hZpos
        simp only [add_zero] at h1 h2; rw [h1, h2] at e2; have := htg _ ax; omega
      · have h1 := hdiv (tg (qOf x)) 0 hZpos; have h2 := hdiv (tg (qOf y)) 0 hZpos
        simp only [add_zero] at h1 h2; rw [h1, h2] at e2
        have := hreal _ _ ax ay e2
        rw [hsx, hsy, this, hx, hy]
    · exfalso
      rw [hmod] at e1
      split_ifs at e1 <;> simp [Nat.mul_mod_left, Nat.mod_eq_of_lt (show 1 < 2 ^ z by omega)] at e1
    · exfalso
      rw [hmod] at e1
      split_ifs at e1 <;> simp [Nat.mul_mod_left, Nat.mod_eq_of_lt (show 1 < 2 ^ z by omega)] at e1
    · rw [hdiv _ _ (by omega), hdiv _ _ (by omega)] at e2
      omega
  have s1 := gc_wr z β (K + 1) base sc hsc (kk5 z K) act5 4 (by norm_num) (by norm_num) hβK hbw hKz
    r0 (fun x => recA_0 st tg P x) hrZ0 hkk hact hkZ hki mem hm
  set c5 : Fin (2 ^ (K + 1)) → ℕ := fun x => cntG z (kk5 z K) act5 r0 x with hc5
  have hc5z : ∀ x : Fin (2 ^ (K + 1)), x.val % 2 = 1 → (c5 x = 0 ↔ ¬ occ st tg (qOf x).val) := by
    intro x hx
    simp only [hc5, cntG]
    rw [card_eq_zero, filter_eq_empty_iff]
    have hmd : ∀ a, a * 2 ^ z / 2 ^ z = a := fun a => Nat.mul_div_cancel a hZpos
    constructor
    · rintro h ⟨q, hq1, hq2⟩
      set y : Fin (2 ^ (K + 1)) := ⟨2 * q.val, by have := q.2; omega⟩
      have hy : y.val % 2 = 0 := by simp [y]
      have hqy : qOf y = q := Fin.ext (by simp only [qOf, y]; omega)
      apply h (mem_univ y)
      rw [hkv, hkv]
      simp only [hy, hx, if_true, show (1 : ℕ) ≠ 0 by norm_num, if_false, hqy, hq1, hq2]
      have hq := hqK x
      refine ⟨by rw [hmd, div_lex _ _ _ (by omega)], Nat.le_succ _, ?_⟩
      · simp only [act5, hr0, recA_2, hy, if_true, decide_eq_true_eq, hqy]
        exact ⟨hq1, by have := hst q; omega⟩
    · intro h y _ hy
      obtain ⟨h1, -, h3⟩ := hy
      simp only [act5, hr0, recA_2, decide_eq_true_eq] at h3
      by_cases hyp : y.val % 2 = 0
      · rw [if_pos hyp] at h3
        rw [hkv, hkv] at h1
        simp only [hyp, hx, if_true, show (1 : ℕ) ≠ 0 by norm_num, if_false, h3.1] at h1
        have hq := hqK x
        rw [hmd, div_lex _ _ _ (by omega)] at h1
        exact h ⟨qOf y, h3.1, h1⟩
      · rw [if_neg hyp] at h3; exact h3.2 rfl
  have hN : 2 ^ (K + 1) = 2 ^ (K + 1 - β) * 2 ^ β := by rw [← pow_add]; congr 1; omega
  unfold freeC
  rw [runD_append, s1]
  rw [map_wr _ _ base _ _ (Nat.two_pow_pos β) hbw hN _ _
    (fun x => lt_of_lt_of_le (pk_lt z 6 _) (Nat.pow_le_pow_right (by norm_num) (by omega))) mem]
  congr 1; funext x
  unfold map5
  apply pk6_congr; intro i hi
  have hr1Z : ∀ i, Function.update (r0 x) 4 (cntG z (kk5 z K) act5 r0 x) i < 2 ^ z := fun i => by
    by_cases h4 : i = 4
    · subst h4; simp only [Function.update_self]; exact hcardZ _
    · rw [Function.update_of_ne h4]; exact hrZ0 x i
  have hdec : ∀ i < 6, ent z (pk z 6 (Function.update (r0 x) 4 (cntG z (kk5 z K) act5 r0 x))) i =
      Function.update (r0 x) 4 (cntG z (kk5 z K) act5 r0 x) i := fun i hi => by
    rw [ent_pk6 z _ i hi, Nat.mod_eq_of_lt (hr1Z i)]
  have hsx := x_split x
  rw [hdec 2 (by norm_num), hdec 4 (by norm_num), Function.update_of_ne (show (2 : ℕ) ≠ 4 by norm_num),
    Function.update_self]
  interval_cases i
  · rw [if_neg (by norm_num), if_neg (by norm_num), hdec 0 (by norm_num),
      Function.update_of_ne (show (0 : ℕ) ≠ 4 by norm_num)]
    simp only [hr0, recA_0]; unfold recW; split_ifs <;> rfl
  · rw [if_neg (by norm_num), if_neg (by norm_num), hdec 1 (by norm_num),
      Function.update_of_ne (show (1 : ℕ) ≠ 4 by norm_num)]
    simp only [hr0]; unfold recA recW; split_ifs <;> rfl
  · rw [if_pos rfl]
    simp only [hr0, recA_2]
    unfold recW code
    by_cases hx : x.val % 2 = 0
    · simp only [hx, if_true]
      rw [if_neg (by have := hst (qOf x); omega)]; rfl
    · simp only [hx, if_false, true_and]
      have := hc5z x (by omega)
      simp only [hc5] at this
      by_cases ho : occ st tg (qOf x).val
      · rw [if_neg (fun h => (this.1 h) ho), if_pos ho]; rfl
      · rw [if_pos (this.2 ho), if_neg ho]; rfl
  · rw [if_neg (by norm_num), if_neg (by norm_num), hdec 3 (by norm_num),
      Function.update_of_ne (show (3 : ℕ) ≠ 4 by norm_num)]
    simp only [hr0, recA_3]; unfold recW; split_ifs <;> rfl
  · rw [if_neg (by norm_num), if_pos rfl]; unfold recW; split_ifs <;> rfl
  · rw [if_neg (by norm_num), if_neg (by norm_num), hdec 5 (by norm_num),
      Function.update_of_ne (show (5 : ℕ) ≠ 4 by norm_num)]
    simp only [hr0]; unfold recA recW; split_ifs <;> rfl
def act6 (f : ℕ → ℕ) : Bool := decide (f 2 = 5)
def act7 (f : ℕ → ℕ) : Bool := decide (f 2 = 0)
noncomputable def c6 (x : Fin (2 ^ (K + 1))) : ℕ :=
  (univ.filter fun y => y ≤ x ∧ code st tg y = 5).card
noncomputable def c7 (x : Fin (2 ^ (K + 1))) : ℕ :=
  (univ.filter fun y => y ≤ x ∧ code st tg y = 0).card
noncomputable def rkC (z β K base sc : ℕ) (hsc : ∀ u, sc ≠ base + u) : Circuit (Word w) :=
  gcC z β (K + 1) base sc hsc (fun f => f 0) act6 1 ++ gcC z β (K + 1) base sc hsc (fun f => f 0) act7 4
theorem recW_0 (c1 c4 : Fin (2 ^ (K + 1)) → ℕ) (x : Fin (2 ^ (K + 1))) : recW st tg P c1 c4 x 0 = x.val := by
  unfold recW; split_ifs <;> rfl
theorem recW_2 (c1 c4 : Fin (2 ^ (K + 1)) → ℕ) (x : Fin (2 ^ (K + 1))) :
    recW st tg P c1 c4 x 2 = code st tg x := by
  unfold recW; split_ifs <;> rfl
theorem code_le (hst : ∀ q, st q ≤ 3) (y : Fin (2 ^ (K + 1))) : code st tg y ≤ 5 := by
  unfold code; have := hst (qOf y); split_ifs <;> omega
theorem recW_lt (z : ℕ) (hKz : 2 ^ (K + 1) < 2 ^ z) (hZ8 : 8 ≤ 2 ^ z) (hst : ∀ q, st q ≤ 3)
    (htgZ : ∀ q, tg q < 2 ^ z) (hP : ∀ q, P q < 2 ^ z) (c1 c4 : Fin (2 ^ (K + 1)) → ℕ)
    (h1 : ∀ x, c1 x < 2 ^ z) (h4 : ∀ x, c4 x < 2 ^ z) (x : Fin (2 ^ (K + 1))) (i : ℕ) :
    recW st tg P c1 c4 x i < 2 ^ z := by
  have hc := code_le st tg hst x
  have : 2 ^ K < 2 ^ z := lt_of_le_of_lt (Nat.pow_le_pow_right (by norm_num) (by omega)) hKz
  have := (qOf x).2
  unfold recW; split_ifs
  · exact mk6_lt z _ _ _ _ _ _ (lt_trans x.2 hKz) (h1 x) (by omega) (htgZ _) (h4 x) (hP _) i
  · exact mk6_lt z _ _ _ _ _ _ (lt_trans x.2 hKz) (h1 x) (by omega) (by omega) (h4 x)
      (Nat.two_pow_pos z) i
theorem rk_wr (z β base sc : ℕ) (hsc : ∀ u, sc ≠ base + u) (hβK : β ≤ K + 1)
    (hbw : z * 8 * 2 ^ β ≤ w) (hKz : 2 ^ (K + 1) < 2 ^ z) (hZ8 : 8 ≤ 2 ^ z)
    (hst : ∀ q, st q ≤ 3) (htgZ : ∀ q, tg q < 2 ^ z) (hP : ∀ q, P q < 2 ^ z)
    (mem : ℕ → Word w) (hm : mem sc = Word.zero w) :
    runD (rkC (w := w) z β K base sc hsc)
      (wrF (z * 8) (2 ^ β) base (2 ^ (K + 1)) (fun x => pk z 6 (recW st tg P (fun _ => 0) (fun _ => 0) x)) mem) =
    wrF (z * 8) (2 ^ β) base (2 ^ (K + 1))
      (fun x => pk z 6 (recW st tg P (c6 st tg) (c7 st tg) x)) mem := by
  classical
  have hcardZ : ∀ (S : Finset (Fin (2 ^ (K + 1)))), S.card < 2 ^ z := fun S =>
    lt_of_le_of_lt (le_trans (card_le_univ S) (by simp)) hKz
  have hkk0 : ∀ f f' : ℕ → ℕ, (∀ i < 6, f i = f' i) → (fun f => f 0) f = (fun f => f 0) f' :=
    fun f f' h => h 0 (by norm_num)
  have hkZ0 : ∀ x : Fin (2 ^ (K + 1)), x.val < 2 ^ z * 2 ^ z := fun x => by
    have := lt_trans x.2 hKz
    have : 2 ^ z ≤ 2 ^ z * 2 ^ z := Nat.le_mul_of_pos_left _ (Nat.two_pow_pos z)
    omega
  have s1 := gc_wr z β (K + 1) base sc hsc (fun f => f 0) act6 1 (by norm_num) (by norm_num) hβK hbw hKz
    (recW st tg P (fun _ => 0) (fun _ => 0)) (recW_0 st tg P _ _)
    (recW_lt st tg P z hKz hZ8 hst htgZ hP _ _ (fun _ => Nat.two_pow_pos z) (fun _ => Nat.two_pow_pos z))
    hkk0 (fun f f' h => by unfold act6; rw [h 2 (by norm_num)])
    (fun x => by simp only [recW_0]; exact hkZ0 x)
    (fun x y h => Fin.ext (by simpa only [recW_0] using h)) mem hm
  have e1 : (fun x => pk z 6 (Function.update (recW st tg P (fun _ => 0) (fun _ => 0) x) 1
      (cntG z (fun f => f 0) act6 (recW st tg P (fun _ => 0) (fun _ => 0)) x))) =
      (fun x => pk z 6 (recW st tg P (c6 st tg) (fun _ => 0) x)) := by
    funext x
    rw [cnt_kk0 z _ act6 (fun y => code st tg y = 5) hKz.le (recW_0 st tg P _ _)
      (fun y => by simp only [act6, recW_2, decide_eq_true_eq])]
    congr 1; unfold recW; split_ifs <;> rw [update_mk6_1] <;> rfl
  have s2 := gc_wr z β (K + 1) base sc hsc (fun f => f 0) act7 4 (by norm_num) (by norm_num) hβK hbw hKz
    (recW st tg P (c6 st tg) (fun _ => 0)) (recW_0 st tg P _ _)
    (recW_lt st tg P z hKz hZ8 hst htgZ hP _ _ (fun _ => hcardZ _) (fun _ => Nat.two_pow_pos z))
    hkk0 (fun f f' h => by unfold act7; rw [h 2 (by norm_num)])
    (fun x => by simp only [recW_0]; exact hkZ0 x)
    (fun x y h => Fin.ext (by simpa only [recW_0] using h)) mem hm
  unfold rkC
  rw [runD_append, s1, e1, s2]
  congr 1; funext x
  rw [cnt_kk0 z _ act7 (fun y => code st tg y = 0) hKz.le (recW_0 st tg P _ _)
    (fun y => by simp only [act7, recW_2, decide_eq_true_eq])]
  congr 1; unfold recW; split_ifs <;> rw [update_mk6_4] <;> rfl
end SmallX.PDum
end
section
set_option autoImplicit false
namespace SmallX.PPair
open OblivCircuit OptCompactLib SmallX.Pack SmallX.PORP SmallX.PSort SmallX.PScan SmallX.PGC
open SmallX.PPeel SmallX.PRank SmallX.PSP SmallX.PDum Finset
open SmallX.PLay (pick pick_spec pick_unique)
variable {w : ℕ}
section cnt
variable {N : ℕ} (A : Fin N → Prop) [DecidablePred A]
def cntL (y : Fin N) : ℕ := (univ.filter fun y' => y' ≤ y ∧ A y').card
theorem cntL_pos (y : Fin N) (hy : A y) : 1 ≤ cntL A y :=
  card_pos.2 ⟨y, mem_filter.2 ⟨mem_univ _, le_rfl, hy⟩⟩
theorem cntL_le (y : Fin N) : cntL A y ≤ (univ.filter A).card :=
  card_le_card (fun y' hy' => by simp only [mem_filter, mem_univ, true_and] at hy' ⊢; exact hy'.2)
theorem cntL_lt (y y' : Fin N) (hy' : A y') (h : y < y') : cntL A y < cntL A y' := by
  unfold cntL
  apply card_lt_card
  refine ⟨fun a ha => ?_, fun hsub => ?_⟩
  · simp only [mem_filter, mem_univ, true_and] at ha ⊢; exact ⟨le_trans ha.1 h.le, ha.2⟩
  · have := hsub (mem_filter.2 ⟨mem_univ _, le_rfl, hy'⟩)
    simp only [mem_filter, mem_univ, true_and] at this
    exact absurd this.1 (not_le.2 h)
theorem cntL_inj (y y' : Fin N) (hy : A y) (hy' : A y') (h : cntL A y = cntL A y') : y = y' := by
  rcases lt_trichotomy y y' with h1 | h1 | h1
  · have := cntL_lt A y y' hy' h1; omega
  · exact h1
  · have := cntL_lt A y' y hy h1; omega
theorem cntL_surj (k : ℕ) (hk1 : 1 ≤ k) (hk : k ≤ (univ.filter A).card) :
    ∃ y, A y ∧ cntL A y = k := by
  classical
  have himg : (univ.filter A).image (cntL A) = Icc 1 (univ.filter A).card := by
    apply eq_of_subset_of_card_le
    · intro c hc
      obtain ⟨y, hy, rfl⟩ := mem_image.1 hc
      have hy' := (mem_filter.1 hy).2
      exact mem_Icc.2 ⟨cntL_pos A y hy', cntL_le A y⟩
    · rw [card_image_of_injOn (fun y hy y' hy' h => cntL_inj A y y' (mem_filter.1 hy).2
        (mem_filter.1 hy').2 h)]
      simp
  have : k ∈ (univ.filter A).image (cntL A) := by rw [himg]; exact mem_Icc.2 ⟨hk1, hk⟩
  obtain ⟨y, hy, hc⟩ := mem_image.1 this
  exact ⟨y, (mem_filter.1 hy).2, hc⟩
end cnt
variable {K : ℕ} (st tg P : Fin (2 ^ K) → ℕ)
theorem c7_eq (x : Fin (2 ^ (K + 1))) : c7 st tg x = cntL (fun y => code st tg y = 0) x := rfl
theorem c6_eq (x : Fin (2 ^ (K + 1))) : c6 st tg x = cntL (fun y => code st tg y = 5) x := rfl
theorem code_even (y : Fin (2 ^ (K + 1))) (h : y.val % 2 = 0) : code st tg y = st (qOf y) := by
  unfold code; rw [if_pos h]
theorem code_odd (y : Fin (2 ^ (K + 1))) (h : y.val % 2 ≠ 0) :
    code st tg y = if occ st tg (qOf y).val then 4 else 5 := by
  classical
  unfold code; rw [if_neg h]
theorem n_dummy (hst : ∀ q, st q ≤ 3) :
    (univ.filter fun y : Fin (2 ^ (K + 1)) => code st tg y = 0).card =
      (univ.filter fun q : Fin (2 ^ K) => st q = 0).card := by
  classical
  have hK : 2 ^ (K + 1) = 2 * 2 ^ K := by ring
  refine card_nbij' (fun y => qOf y) (fun q => ⟨2 * q.val, by have := q.2; omega⟩) ?_ ?_ ?_ ?_
  · intro y hy
    simp only [coe_filter, mem_univ, true_and, Set.mem_ofPred_eq] at hy ⊢
    by_cases h : y.val % 2 = 0
    · rwa [code_even st tg y h] at hy
    · rw [code_odd st tg y h] at hy; split_ifs at hy
  · intro q hq
    simp only [coe_filter, mem_univ, true_and, Set.mem_ofPred_eq] at hq ⊢
    rw [code_even st tg _ (by simp)]
    have : qOf (K := K) ⟨2 * q.val, by have := q.2; omega⟩ = q := Fin.ext (by simp only [qOf]; omega)
    rw [this]; exact hq
  · intro y hy
    simp only [coe_filter, mem_univ, true_and, Set.mem_ofPred_eq] at hy
    have h : y.val % 2 = 0 := by
      by_contra h; rw [code_odd st tg y h] at hy; split_ifs at hy
    apply Fin.ext; simp only [qOf]; omega
  · intro q _; apply Fin.ext; simp only [qOf]; omega
theorem n_free (hst : ∀ q, st q ≤ 3) :
    (univ.filter fun y : Fin (2 ^ (K + 1)) => code st tg y = 5).card =
      (univ.filter fun s : Fin (2 ^ K) => ¬ occ st tg s.val).card := by
  classical
  have hK : 2 ^ (K + 1) = 2 * 2 ^ K := by ring
  refine card_nbij' (fun y => qOf y) (fun s => ⟨2 * s.val + 1, by have := s.2; omega⟩) ?_ ?_ ?_ ?_
  · intro y hy
    simp only [coe_filter, mem_univ, true_and, Set.mem_ofPred_eq] at hy ⊢
    by_cases h : y.val % 2 = 0
    · rw [code_even st tg y h] at hy
      exfalso; have := hst (qOf y); omega
    · rw [code_odd st tg y h] at hy; split_ifs at hy with h1 <;> first | exact h1 | omega
  · intro s hs
    simp only [coe_filter, mem_univ, true_and, Set.mem_ofPred_eq] at hs ⊢
    rw [code_odd st tg _ (by simp)]
    have : qOf (K := K) ⟨2 * s.val + 1, by have := s.2; omega⟩ = s := Fin.ext (by simp only [qOf]; omega)
    rw [this, if_neg hs]
  · intro y hy
    simp only [coe_filter, mem_univ, true_and, Set.mem_ofPred_eq] at hy
    have h : y.val % 2 ≠ 0 := by
      intro h; rw [code_even st tg y h] at hy; have := hst (qOf y); omega
    apply Fin.ext; simp only [qOf]; omega
  · intro s _; apply Fin.ext; simp only [qOf]; omega
theorem n_eq (hst : ∀ q, st q ≤ 3) (htg : ∀ q, st q ≠ 0 → tg q < 2 ^ K)
    (hreal : ∀ q q', st q ≠ 0 → st q' ≠ 0 → tg q = tg q' → q = q') :
    (univ.filter fun y : Fin (2 ^ (K + 1)) => code st tg y = 0).card =
      (univ.filter fun y : Fin (2 ^ (K + 1)) => code st tg y = 5).card := by
  classical
  rw [n_dummy st tg hst, n_free st tg hst]
  have h1 := card_filter_add_card_filter_not (s := (univ : Finset (Fin (2 ^ K))))
    (fun q => st q = 0)
  have h2 := card_filter_add_card_filter_not (s := (univ : Finset (Fin (2 ^ K))))
    (fun s => ¬ occ st tg s.val)
  have h3 : (univ.filter fun q : Fin (2 ^ K) => ¬ st q = 0).card =
      (univ.filter fun s : Fin (2 ^ K) => ¬ ¬ occ st tg s.val).card := by
    refine card_bij (fun q hq => (⟨tg q, htg q (mem_filter.1 hq).2⟩ : Fin (2 ^ K))) ?_ ?_ ?_
    · intro q hq
      simp only [mem_filter, mem_univ, true_and, not_not]
      exact ⟨q, (mem_filter.1 hq).2, rfl⟩
    · intro q hq q' hq' he
      exact hreal q q' (mem_filter.1 hq).2 (mem_filter.1 hq').2 (by simpa using congrArg Fin.val he)
    · intro s hs
      simp only [mem_filter, mem_univ, true_and, not_not] at hs
      obtain ⟨q, hq1, hq2⟩ := hs
      exact ⟨q, mem_filter.2 ⟨mem_univ _, hq1⟩, Fin.ext hq2⟩
  omega
def kkD (K : ℕ) (f : ℕ → ℕ) : ℕ :=
  if f 2 = 0 then 2 * (f 4 - 1) else if f 2 = 5 then 2 * (f 1 - 1) + 1 else 2 ^ (K + 1) + f 0
noncomputable def kD (y : Fin (2 ^ (K + 1))) : ℕ :=
  if code st tg y = 0 then 2 * (c7 st tg y - 1) else if code st tg y = 5 then 2 * (c6 st tg y - 1) + 1
  else 2 ^ (K + 1) + y.val
theorem kkD_recW (y : Fin (2 ^ (K + 1))) :
    kkD K (recW st tg P (c6 st tg) (c7 st tg) y) = kD st tg y := by
  unfold kkD kD; rw [recW_2, recW_0]
  have h1 : recW st tg P (c6 st tg) (c7 st tg) y 1 = c6 st tg y := by unfold recW; split_ifs <;> rfl
  have h4 : recW st tg P (c6 st tg) (c7 st tg) y 4 = c7 st tg y := by unfold recW; split_ifs <;> rfl
  rw [h1, h4]
noncomputable def nD : ℕ := (univ.filter fun y : Fin (2 ^ (K + 1)) => code st tg y = 0).card
theorem nD_le (hst : ∀ q, st q ≤ 3) : nD st tg ≤ 2 ^ K := by
  unfold nD; rw [n_dummy st tg hst]
  exact le_trans (card_le_univ _) (by simp)
theorem kD_lt (hst : ∀ q, st q ≤ 3) (htg : ∀ q, st q ≠ 0 → tg q < 2 ^ K)
    (hreal : ∀ q q', st q ≠ 0 → st q' ≠ 0 → tg q = tg q' → q = q') (y : Fin (2 ^ (K + 1))) :
    (code st tg y = 0 ∨ code st tg y = 5) → kD st tg y < 2 * nD st tg := by
  intro h
  have hn := n_eq st tg hst htg hreal
  unfold kD
  rcases h with h | h
  · rw [if_pos h]
    have := cntL_le (fun y => code st tg y = 0) y
    have := cntL_pos (fun y => code st tg y = 0) y h
    rw [← c7_eq] at *; unfold nD; omega
  · rw [if_neg (by omega), if_pos h]
    have := cntL_le (fun y => code st tg y = 5) y
    have := cntL_pos (fun y => code st tg y = 5) y h
    rw [← c6_eq] at *; unfold nD; omega
theorem kD_inj (hst : ∀ q, st q ≤ 3) (htg : ∀ q, st q ≠ 0 → tg q < 2 ^ K)
    (hreal : ∀ q q', st q ≠ 0 → st q' ≠ 0 → tg q = tg q' → q = q') (x y : Fin (2 ^ (K + 1)))
    (h : kD st tg x = kD st tg y) : x = y := by
  have hK := nD_le st tg hst
  have hlx := kD_lt st tg hst htg hreal x
  have hly := kD_lt st tg hst htg hreal y
  have hK2 : 2 ^ (K + 1) = 2 * 2 ^ K := by ring
  by_cases ax : code st tg x = 0 ∨ code st tg x = 5 <;> by_cases ay : code st tg y = 0 ∨ code st tg y = 5
  · have hx := hlx ax; have hy := hly ay
    unfold kD at h
    rcases ax with ax | ax <;> rcases ay with ay | ay
    · rw [if_pos ax, if_pos ay] at h
      have p1 := cntL_pos (fun y => code st tg y = 0) x ax
      have p2 := cntL_pos (fun y => code st tg y = 0) y ay
      rw [← c7_eq] at p1 p2
      exact cntL_inj (fun y => code st tg y = 0) x y ax ay (by rw [← c7_eq, ← c7_eq]; omega)
    · rw [if_pos ax, if_neg (by omega), if_pos ay] at h; omega
    · rw [if_neg (by omega), if_pos ax, if_pos ay] at h; omega
    · rw [if_neg (by omega), if_pos ax, if_neg (by omega), if_pos ay] at h
      have p1 := cntL_pos (fun y => code st tg y = 5) x ax
      have p2 := cntL_pos (fun y => code st tg y = 5) y ay
      rw [← c6_eq] at p1 p2
      exact cntL_inj (fun y => code st tg y = 5) x y ax ay (by rw [← c6_eq, ← c6_eq]; omega)
  · exfalso
    have hx := hlx ax
    have : kD st tg y = 2 ^ (K + 1) + y.val := by
      unfold kD; push Not at ay; rw [if_neg ay.1, if_neg ay.2]
    omega
  · exfalso
    have hy := hly ay
    have : kD st tg x = 2 ^ (K + 1) + x.val := by
      unfold kD; push Not at ax; rw [if_neg ax.1, if_neg ax.2]
    omega
  · push Not at ax ay
    unfold kD at h; rw [if_neg ax.1, if_neg ax.2, if_neg ay.1, if_neg ay.2] at h
    exact Fin.ext (by omega)
theorem kD_cover (hst : ∀ q, st q ≤ 3) (htg : ∀ q, st q ≠ 0 → tg q < 2 ^ K)
    (hreal : ∀ q q', st q ≠ 0 → st q' ≠ 0 → tg q = tg q' → q = q') :
    ∀ k < 2 * nD st tg, ∃ y, kD st tg y = k := by
  intro k hk
  have hn := n_eq st tg hst htg hreal
  obtain ⟨j, rfl | rfl⟩ : ∃ j, k = 2 * j ∨ k = 2 * j + 1 := ⟨k / 2, by omega⟩
  · obtain ⟨y, hy, hc⟩ := cntL_surj (fun y => code st tg y = 0) (j + 1) (by omega) (by unfold nD at hk; omega)
    refine ⟨y, ?_⟩; unfold kD; rw [if_pos hy, c7_eq, hc]; omega
  · obtain ⟨y, hy, hc⟩ := cntL_surj (fun y => code st tg y = 5) (j + 1) (by omega)
      (by unfold nD at hk; omega)
    refine ⟨y, ?_⟩; unfold kD; rw [if_neg (by omega), if_pos hy, c6_eq, hc]; omega
theorem dummy_pos (hst : ∀ q, st q ≤ 3) (htg : ∀ q, st q ≠ 0 → tg q < 2 ^ K)
    (hreal : ∀ q q', st q ≠ 0 → st q' ≠ 0 → tg q = tg q' → q = q')
    (σ : Equiv.Perm (Fin (2 ^ (K + 1)))) (hσ : StrictMono (fun p => kD st tg (σ p)))
    (p : Fin (2 ^ (K + 1))) (hp : code st tg (σ p) = 0) :
    p.val % 2 = 0 ∧ ∃ h : p.val + 1 < 2 ^ (K + 1),
      code st tg (σ ⟨p.val + 1, h⟩) = 5 ∧ c6 st tg (σ ⟨p.val + 1, h⟩) = c7 st tg (σ p) := by
  have hpre := smono_prefix _ hσ (2 * nD st tg) (fun k hk => by
    obtain ⟨y, hy⟩ := kD_cover st tg hst htg hreal k hk
    exact ⟨σ.symm y, by simp [hy]⟩)
  have hlt := kD_lt st tg hst htg hreal (σ p) (Or.inl hp)
  have hge := smono_ge _ hσ p
  have hpv := hpre p (by omega)
  have hK := nD_le st tg hst
  have hK2 : 2 ^ (K + 1) = 2 * 2 ^ K := by ring
  have hkd : kD st tg (σ p) = 2 * (c7 st tg (σ p) - 1) := by unfold kD; rw [if_pos hp]
  refine ⟨by omega, by omega, ?_⟩
  have hp1 : p.val + 1 < 2 * nD st tg := by omega
  have h1 := hpre ⟨p.val + 1, by omega⟩ hp1
  simp only at h1
  set y := σ ⟨p.val + 1, by omega⟩
  unfold kD at h1
  by_cases a0 : code st tg y = 0
  · rw [if_pos a0] at h1; omega
  · rw [if_neg a0] at h1
    by_cases a5 : code st tg y = 5
    · rw [if_pos a5] at h1
      refine ⟨a5, ?_⟩
      have := cntL_pos (fun y => code st tg y = 0) (σ p) hp
      have p2 := cntL_pos (fun y => code st tg y = 5) y a5
      rw [← c7_eq] at this
      rw [← c6_eq] at p2
      omega
    · rw [if_neg a5] at h1; omega
theorem smono_key (z : ℕ) {N : ℕ} (kv : Fin N → ℕ) (rv : Fin N → ℕ → ℕ)
    (hk : ∀ p, kv p < 2 ^ z * 2 ^ z) (hi : Function.Injective kv)
    (h : StrictMono (fun p => kenc z (kv p) (rv p))) : StrictMono kv := by
  intro p q hpq
  have h1 := h hpq
  simp only at h1
  rw [kenc_eq z _ _ (hk p), kenc_eq z _ _ (hk q)] at h1
  have h2 := Nat.div_le_div_right (c := 2 ^ (z * 6)) h1.le
  rw [div_lex _ _ _ (pk6_lt z _), div_lex _ _ _ (pk6_lt z _)] at h2
  exact lt_of_le_of_ne h2 (fun he => by rw [hi he] at h1; exact lt_irrefl _ h1)
def Fd (z : ℕ) (f : ℕ → ℕ) (r : ℕ) : ℕ :=
  kenc z (ent z (f r) 0 * 2 ^ z) (fun i => if i = 3 ∧ r % 2 = 0 ∧ ent z (f r) 2 = 0 then
    ent z (f (r + 1)) 3 else ent z (f r) i)
noncomputable def pairC (z β K base sc : ℕ) (hsc : ∀ u, sc ≠ base + u) : Circuit (Word w) :=
  spC z β (K + 1) base (kkD K) (lmapC (z * 8) (2 ^ β) sc base hsc (Fd z) (2 ^ (K + 1 - β)))
noncomputable def fsl (x : Fin (2 ^ (K + 1))) : ℕ :=
  match pick (fun y => code st tg y = 5 ∧ c6 st tg y = c7 st tg x) with
  | some y => (qOf y).val
  | none => 0
noncomputable def recG (x : Fin (2 ^ (K + 1))) : ℕ → ℕ :=
  if code st tg x = 0 then Function.update (recW st tg P (c6 st tg) (c7 st tg) x) 3 (fsl st tg x)
  else recW st tg P (c6 st tg) (c7 st tg) x
theorem pair_wr (z β base sc : ℕ) (hsc : ∀ u, sc ≠ base + u) (hβ1 : 1 ≤ β) (hβK : β ≤ K + 1)
    (hbw : z * 8 * 2 ^ β ≤ w) (hKz : 2 ^ (K + 1) < 2 ^ z) (hZ8 : 8 ≤ 2 ^ z)
    (hst : ∀ q, st q ≤ 3) (htgZ : ∀ q, tg q < 2 ^ z) (hP : ∀ q, P q < 2 ^ z)
    (htg : ∀ q, st q ≠ 0 → tg q < 2 ^ K)
    (hreal : ∀ q q', st q ≠ 0 → st q' ≠ 0 → tg q = tg q' → q = q')
    (mem : ℕ → Word w) (hm : mem sc = Word.zero w) :
    runD (pairC (w := w) z β K base sc hsc)
      (wrF (z * 8) (2 ^ β) base (2 ^ (K + 1)) (fun x => pk z 6 (recW st tg P (c6 st tg) (c7 st tg) x)) mem) =
    wrF (z * 8) (2 ^ β) base (2 ^ (K + 1)) (fun x => pk z 6 (recG st tg P x)) mem := by
  classical
  have hcardZ : ∀ (S : Finset (Fin (2 ^ (K + 1)))), S.card < 2 ^ z := fun S =>
    lt_of_le_of_lt (le_trans (card_le_univ S) (by simp)) hKz
  set r := recW st tg P (c6 st tg) (c7 st tg) with hr
  have hrZ : ∀ x i, r x i < 2 ^ z := recW_lt st tg P z hKz hZ8 hst htgZ hP _ _ (fun _ => hcardZ _)
    (fun _ => hcardZ _)
  have hkr : ∀ x, kkD K (r x) = kD st tg x := kkD_recW st tg P
  have hr0 : ∀ y, r y 0 = y.val := recW_0 st tg P _ _
  have hr2 : ∀ y, r y 2 = code st tg y := recW_2 st tg P _ _
  have hK := nD_le st tg hst
  have hK2 : 2 ^ (K + 1) = 2 * 2 ^ K := by ring
  have hzK : K + 1 < z := (Nat.pow_lt_pow_iff_right (by norm_num)).1 hKz
  have hZZ : 2 ^ (K + 2) ≤ 2 ^ z := Nat.pow_le_pow_right (by norm_num) (by omega)
  have hK4 : 2 ^ (K + 2) = 2 * 2 ^ (K + 1) := by ring
  have hZ1 : 1 ≤ 2 ^ z := Nat.one_le_two_pow
  have hkZ : ∀ x, kkD K (r x) < 2 ^ z * 2 ^ z := by
    intro x; rw [hkr]
    have : kD st tg x < 2 ^ (K + 2) := by
      unfold kD
      have := cntL_le (fun y => code st tg y = 0) x
      have := cntL_le (fun y => code st tg y = 5) x
      have := n_eq st tg hst htg hreal
      rw [← c7_eq] at *; rw [← c6_eq] at *
      have := x.2
      unfold nD at hK
      split_ifs <;> omega
    have : 2 ^ z ≤ 2 ^ z * 2 ^ z := Nat.le_mul_of_pos_left _ (Nat.two_pow_pos z)
    omega
  have hki : ∀ x y, kkD K (r x) = kkD K (r y) → x = y := fun x y h => by
    rw [hkr, hkr] at h; exact kD_inj st tg hst htg hreal x y h
  have hN : 2 ^ (K + 1) = 2 ^ (K + 1 - β) * 2 ^ β := by rw [← pow_add]; congr 1; omega
  set Ψ : Equiv.Perm (Fin (2 ^ (K + 1))) → Fin (2 ^ (K + 1)) → ℕ → ℕ := fun σ p =>
    if h : code st tg (σ p) = 0 ∧ p.val + 1 < 2 ^ (K + 1) then
      Function.update (r (σ p)) 3 (r (σ ⟨p.val + 1, h.2⟩) 3) else r (σ p) with hΨ
  have hΨZ : ∀ σ p i, Ψ σ p i < 2 ^ z := by
    intro σ p i; simp only [hΨ]; split_ifs with h
    · by_cases hi : i = 3
      · subst hi; simp only [Function.update_self]; exact hrZ _ 3
      · rw [Function.update_of_ne hi]; exact hrZ _ i
    · exact hrZ _ i
  obtain ⟨σ, hsm, heq⟩ := sp_wr z β (K + 1) base (kkD K)
    (lmapC (z * 8) (2 ^ β) sc base hsc (Fd z) (2 ^ (K + 1 - β))) hβK hbw hKz r
    (recW_0 st tg P _ _) hrZ
    (fun f f' h => by unfold kkD; rw [h 0 (by norm_num), h 1 (by norm_num), h 2 (by norm_num),
      h 4 (by norm_num)]) hkZ hki mem (lOut (2 ^ β) (Fd z))
    (fun u hu => lmap_wr (z * 8) (2 ^ β) sc base (2 ^ (K + 1)) (2 ^ (K + 1 - β)) hsc (Fd z)
      (Nat.two_pow_pos β) hbw hN u hu (fun f r => kenc_lt z _ _) mem hm)
    Ψ hΨZ (by
      intro σ hsm p
      have hsk : StrictMono (fun p => kD st tg (σ p)) := by
        have := smono_key z (fun p => kkD K (r (σ p))) (fun p => r (σ p)) (fun p => hkZ _)
          (fun p q h => σ.injective (hki _ _ h)) hsm
        simpa only [hkr] using this
      set u := fun p => kenc z (kkD K (r (σ p))) (r (σ p)) with hu
      have hent : ∀ p, ∀ i < 6, ent z (u p) i = r (σ p) i := fun p i hi => by
        simp only [hu]; rw [ent_kenc z _ _ i hi, Nat.mod_eq_of_lt (hrZ _ i)]
      obtain ⟨rr, hrr, hrr2, e0, -, e2⟩ := pairW β hβ1 hβK u p
      show Fd z (wd (2 ^ β) u (p.val / 2 ^ β)) (p.val % 2 ^ β) = _
      rw [hrr]; unfold Fd; rw [e0, hent p 0 (by norm_num), hr0]
      apply kenc_congr; intro i hi
      rw [hent p 2 (by norm_num), hr2]
      simp only [hΨ]
      by_cases hc : code st tg (σ p) = 0
      · obtain ⟨hpe, h1, -, -⟩ := dummy_pos st tg hst htg hreal σ hsk p hc
        rw [dif_pos ⟨hc, h1⟩]
        by_cases hi3 : i = 3
        · subst hi3
          rw [if_pos ⟨rfl, by omega, hc⟩, Function.update_self]
          have hrr' : rr + 1 = rr - rr % 2 + 1 := by omega
          rw [hrr', e2 (by omega), hent _ 3 (by norm_num)]
          congr 3; omega
        · rw [if_neg (fun h => hi3 h.1), Function.update_of_ne hi3, hent p i hi]
      · rw [dif_neg (fun h => hc h.1), if_neg (fun h => hc h.2.2), hent p i hi])
  unfold pairC
  rw [heq]
  congr 1; funext x
  congr 1
  have hsk : StrictMono (fun p => kD st tg (σ p)) := by
    have := smono_key z (fun p => kkD K (r (σ p))) (fun p => r (σ p)) (fun p => hkZ _)
      (fun p q h => σ.injective (hki _ _ h)) hsm
    simpa only [hkr] using this
  simp only [hΨ, Equiv.apply_symm_apply]
  unfold recG
  by_cases hc : code st tg x = 0
  · have hc' : code st tg (σ (σ.symm x)) = 0 := by rw [Equiv.apply_symm_apply]; exact hc
    obtain ⟨-, h1, hy5, hyc⟩ := dummy_pos st tg hst htg hreal σ hsk (σ.symm x) hc'
    rw [Equiv.apply_symm_apply] at hyc
    rw [dif_pos ⟨hc, h1⟩, if_pos hc]
    congr 1
    set y := σ ⟨(σ.symm x).val + 1, h1⟩
    have hyo : y.val % 2 ≠ 0 := by
      intro h; rw [code_even st tg y h] at hy5; have := hst (qOf y); omega
    have h3 : r y 3 = (qOf y).val := by simp only [hr]; unfold recW; rw [if_neg hyo]; rfl
    rw [h3]
    unfold fsl
    rw [pick_unique _ y ⟨hy5, hyc⟩ (fun y' hy' => cntL_inj (fun y => code st tg y = 5) y' y hy'.1 hy5
      (by rw [← c6_eq, ← c6_eq, hy'.2, hyc]))]
  · rw [dif_neg (fun h => hc h.1), if_neg hc]
end SmallX.PPair
end
section
set_option autoImplicit false
namespace SmallX.PRoute
open OblivCircuit OptCompactLib SmallX.Pack SmallX.PORP SmallX.PSort SmallX.PScan SmallX.PGC
open SmallX.PPeel SmallX.PRank SmallX.PSP SmallX.PDum SmallX.PPair Finset
open SmallX.PLay (pick pick_spec pick_unique)
variable {w : ℕ} {K : ℕ} (st tg P : Fin (2 ^ K) → ℕ)
def kkE (K : ℕ) (f : ℕ → ℕ) : ℕ := if f 2 ≤ 3 then f 5 else 2 ^ K + f 3
noncomputable def posC (z β K base : ℕ) : Circuit (Word w) := soC z β (K + 1) base (kkE K)
def itm (q : Fin (2 ^ K)) : Fin (2 ^ (K + 1)) :=
  ⟨2 * q.val, by have := q.2; have : 2 ^ (K + 1) = 2 * 2 ^ K := by ring
                 omega⟩
theorem qOf_itm (q : Fin (2 ^ K)) : qOf (itm q) = q := Fin.ext (by simp only [qOf, itm]; omega)
noncomputable def gS (q : Fin (2 ^ K)) : ℕ := recG st tg P (itm q) 3
theorem recG_fields (hst : ∀ q, st q ≤ 3) (y : Fin (2 ^ (K + 1))) :
    recG st tg P y 2 = code st tg y ∧ recG st tg P y 0 = y.val ∧
    (y.val % 2 = 0 → recG st tg P y 5 = P (qOf y)) ∧
    (y.val % 2 ≠ 0 → recG st tg P y 3 = (qOf y).val) := by
  unfold recG
  have hu : ∀ (c : ℕ) (i : ℕ), i ≠ 3 →
      Function.update (recW st tg P (c6 st tg) (c7 st tg) y) 3 c i = recW st tg P (c6 st tg) (c7 st tg) y i :=
    fun c i hi => Function.update_of_ne hi _ _
  split_ifs with hc
  · have hev : y.val % 2 = 0 := by
      by_contra h; rw [code_odd st tg y h] at hc; split_ifs at hc
    refine ⟨by rw [hu _ 2 (by norm_num), recW_2], by rw [hu _ 0 (by norm_num), recW_0],
      fun _ => by rw [hu _ 5 (by norm_num)]; unfold recW; rw [if_pos hev]; rfl, fun h => absurd hev h⟩
  · refine ⟨recW_2 st tg P _ _ y, recW_0 st tg P _ _ y, fun h => ?_, fun h => ?_⟩
    · unfold recW; rw [if_pos h]; rfl
    · unfold recW; rw [if_neg h]; rfl
theorem pos_wr (z β base : ℕ) (hβK : β ≤ K + 1) (hbw : z * 8 * 2 ^ β ≤ w)
    (hKz : 2 ^ (K + 1) < 2 ^ z) (hZ8 : 8 ≤ 2 ^ z)
    (hst : ∀ q, st q ≤ 3) (htgZ : ∀ q, tg q < 2 ^ z)
    (hPK : ∀ q, P q < 2 ^ K) (hPi : ∀ q q', P q = P q' → q = q')
    (htgK : ∀ q, tg q < 2 ^ K) (mem : ℕ → Word w) :
    ∃ σ : Equiv.Perm (Fin (2 ^ (K + 1))), (∀ p : Fin (2 ^ (K + 1)), p.val < 2 ^ K →
        (σ p).val % 2 = 0 ∧ P (qOf (σ p)) = p.val) ∧
      runD (posC (w := w) z β K base)
        (wrF (z * 8) (2 ^ β) base (2 ^ (K + 1)) (fun x => pk z 6 (recG st tg P x)) mem) =
      wrF (z * 8) (2 ^ β) base (2 ^ (K + 1)) (fun p => pk z 6 (recG st tg P (σ p))) mem := by
  classical
  have hK2 : 2 ^ (K + 1) = 2 * 2 ^ K := by ring
  have hzK : K + 1 < z := (Nat.pow_lt_pow_iff_right (by norm_num)).1 hKz
  have hKZ : 2 ^ K < 2 ^ z := lt_of_le_of_lt (Nat.pow_le_pow_right (by norm_num) (by omega)) hKz
  have hcardZ : ∀ (S : Finset (Fin (2 ^ (K + 1)))), S.card < 2 ^ z := fun S =>
    lt_of_le_of_lt (le_trans (card_le_univ S) (by simp)) hKz
  have hPZ : ∀ q, P q < 2 ^ z := fun q => lt_trans (hPK q) hKZ
  have hWZ := recW_lt st tg P z hKz hZ8 hst htgZ hPZ (c6 st tg) (c7 st tg)
    (fun x => hcardZ (univ.filter fun y => y ≤ x ∧ code st tg y = 5))
    (fun x => hcardZ (univ.filter fun y => y ≤ x ∧ code st tg y = 0))
  have hrZ : ∀ x i, recG st tg P x i < 2 ^ z := by
    intro x i; unfold recG; split_ifs
    · by_cases hi : i = 3
      · subst hi; simp only [Function.update_self]
        unfold fsl; split
        · exact lt_trans (qOf _).2 hKZ
        · exact Nat.two_pow_pos z
      · rw [Function.update_of_ne hi]; exact hWZ x i
    · exact hWZ x i
  have hkv : ∀ y : Fin (2 ^ (K + 1)), kkE K (recG st tg P y) =
      if y.val % 2 = 0 then P (qOf y) else 2 ^ K + (qOf y).val := by
    intro y
    obtain ⟨h2, -, h5, h3⟩ := recG_fields st tg P hst y
    unfold kkE; rw [h2]
    by_cases hy : y.val % 2 = 0
    · rw [if_pos (by rw [code_even st tg y hy]; exact hst _), if_pos hy, h5 hy]
    · rw [if_neg (by rw [code_odd st tg y hy]; split_ifs <;> omega), if_neg hy, h3 hy]
  have hkZ : ∀ y, kkE K (recG st tg P y) < 2 ^ z * 2 ^ z := by
    intro y; rw [hkv]
    have : 2 ^ z ≤ 2 ^ z * 2 ^ z := Nat.le_mul_of_pos_left _ (Nat.two_pow_pos z)
    have := (qOf y).2; have := hPK (qOf y)
    split_ifs <;> omega
  have hki : ∀ x y, kkE K (recG st tg P x) = kkE K (recG st tg P y) → x = y := by
    intro x y h
    rw [hkv, hkv] at h
    have hx := x_split x; have hy := x_split y
    have := (qOf x).2; have := (qOf y).2; have := hPK (qOf x); have := hPK (qOf y)
    apply Fin.ext
    split_ifs at h with h1 h2 h2
    · have := hPi _ _ h; rw [hx, hy, this, h1, h2]
    · omega
    · omega
    · have : qOf x = qOf y := Fin.ext (by omega)
      rw [hx, hy, this]; omega
  obtain ⟨σ, hsm, heq⟩ := so_wr z β (K + 1) base (kkE K) hβK hbw (recG st tg P) hrZ
    (fun f f' h => by unfold kkE; rw [h 2 (by norm_num), h 3 (by norm_num), h 5 (by norm_num)])
    hkZ hki mem
  refine ⟨σ, ?_, heq⟩
  have hpre := smono_prefix _ hsm (2 ^ (K + 1)) (by
    intro k hk
    by_cases hkK : k < 2 ^ K
    ·
      have hsurj : Function.Surjective (fun q : Fin (2 ^ K) => (⟨P q, hPK q⟩ : Fin (2 ^ K))) :=
        Finite.injective_iff_surjective.1 (fun q q' h => hPi q q' (by simpa using congrArg Fin.val h))
      obtain ⟨q, hq⟩ := hsurj ⟨k, hkK⟩
      refine ⟨σ.symm (itm q), ?_⟩
      simp only [Equiv.apply_symm_apply]
      rw [hkv, if_pos (by simp [itm]), qOf_itm]; simpa using congrArg Fin.val hq
    · set s : Fin (2 ^ K) := ⟨k - 2 ^ K, by omega⟩
      refine ⟨σ.symm ⟨2 * s.val + 1, by have := s.2; omega⟩, ?_⟩
      simp only [Equiv.apply_symm_apply]
      rw [hkv, if_neg (by simp)]
      simp only [qOf, s]; omega)
  intro p hp
  have h1 := hpre p p.2
  try simp only at h1
  rw [hkv] at h1
  split_ifs at h1 with h
  · exact ⟨h, h1⟩
  · omega
theorem fsl_spec (hst : ∀ q, st q ≤ 3) (htg : ∀ q, st q ≠ 0 → tg q < 2 ^ K)
    (hreal : ∀ q q', st q ≠ 0 → st q' ≠ 0 → tg q = tg q' → q = q') (x : Fin (2 ^ (K + 1)))
    (hx : code st tg x = 0) : ∃ y, code st tg y = 5 ∧ c6 st tg y = c7 st tg x ∧ fsl st tg x = (qOf y).val := by
  classical
  have hn := n_eq st tg hst htg hreal
  have h1 := cntL_pos (fun y => code st tg y = 0) x hx
  have h2 := cntL_le (fun y => code st tg y = 0) x
  rw [← c7_eq] at h1 h2
  obtain ⟨y, hy, hc⟩ := cntL_surj (fun y => code st tg y = 5) (c7 st tg x) h1 (by omega)
  rw [← c6_eq] at hc
  refine ⟨y, hy, hc, ?_⟩
  unfold fsl
  rw [pick_unique _ y ⟨hy, hc⟩ (fun y' hy' => cntL_inj (fun y => code st tg y = 5) y' y hy'.1 hy
    (by rw [← c6_eq, ← c6_eq, hy'.2, hc]))]
theorem gS_eq (hst : ∀ q, st q ≤ 3) (q : Fin (2 ^ K)) :
    gS st tg P q = if st q = 0 then fsl st tg (itm q) else tg q := by
  unfold gS recG
  have hc : code st tg (itm q) = st q := by rw [code_even st tg _ (by simp [itm]), qOf_itm]
  rw [hc]
  split_ifs with h
  · simp
  · unfold recW; rw [if_pos (by simp [itm]), qOf_itm]; rfl
theorem gS_lt (hst : ∀ q, st q ≤ 3) (htg : ∀ q, st q ≠ 0 → tg q < 2 ^ K)
    (hreal : ∀ q q', st q ≠ 0 → st q' ≠ 0 → tg q = tg q' → q = q') (q : Fin (2 ^ K)) :
    gS st tg P q < 2 ^ K := by
  rw [gS_eq st tg P hst]
  split_ifs with h
  · obtain ⟨y, -, -, he⟩ := fsl_spec st tg hst htg hreal (itm q)
      (by rw [code_even st tg _ (by simp [itm]), qOf_itm]; exact h)
    rw [he]; exact (qOf y).2
  · exact htg q h
theorem gS_inj (hst : ∀ q, st q ≤ 3) (htg : ∀ q, st q ≠ 0 → tg q < 2 ^ K)
    (hreal : ∀ q q', st q ≠ 0 → st q' ≠ 0 → tg q = tg q' → q = q') (q q' : Fin (2 ^ K))
    (h : gS st tg P q = gS st tg P q') : q = q' := by
  classical
  have hcd : ∀ q, st q = 0 → code st tg (itm q) = 0 := fun q h => by
    rw [code_even st tg _ (by simp [itm]), qOf_itm]; exact h
  rw [gS_eq st tg P hst, gS_eq st tg P hst] at h
  have hfree : ∀ q, st q = 0 → ∀ q', st q' ≠ 0 → fsl st tg (itm q) ≠ tg q' := by
    intro q hq q' hq' he
    obtain ⟨y, hy, -, hf⟩ := fsl_spec st tg hst htg hreal (itm q) (hcd q hq)
    have hyo : y.val % 2 ≠ 0 := by
      intro h; rw [code_even st tg y h] at hy; have := hst (qOf y); omega
    rw [code_odd st tg y hyo] at hy
    split_ifs at hy with ho <;> first | omega | exact ho ⟨q', hq', by rw [← he, hf]⟩
  split_ifs at h with h1 h2 h2
  · obtain ⟨y, hy, hc, hf⟩ := fsl_spec st tg hst htg hreal (itm q) (hcd q h1)
    obtain ⟨y', hy', hc', hf'⟩ := fsl_spec st tg hst htg hreal (itm q') (hcd q' h2)
    rw [hf, hf'] at h
    have hyo : y.val % 2 ≠ 0 := by
      intro h; rw [code_even st tg y h] at hy; have := hst (qOf y); omega
    have hyo' : y'.val % 2 ≠ 0 := by
      intro h; rw [code_even st tg y' h] at hy'; have := hst (qOf y'); omega
    have hyy : y = y' := Fin.ext (by rw [x_split y, x_split y', h]; omega)
    subst hyy
    have := cntL_inj (fun y => code st tg y = 0) (itm q) (itm q') (hcd q h1) (hcd q' h2)
      (by rw [← c7_eq, ← c7_eq, ← hc, ← hc'])
    rw [← qOf_itm q, this, qOf_itm]
  · exact absurd h (hfree q h1 q' h2)
  · exact absurd h.symm (hfree q' h2 q h1)
  · exact hreal q q' h1 h2 h
end SmallX.PRoute
end
section
set_option autoImplicit false
namespace SmallX.PTgt
open OblivRAMLib.CkPeel Finset SmallX.PRank
open SmallX.PLay
variable {K j : ℕ}
theorem tgt_good (R m₁ : ℕ) (e : Fin (2 ^ K) → Option (SmallX.Bins j))
    (hm : nAct (stR R e) ≤ m₁) (hK : 3 * 2 ^ j + m₁ ≤ 2 ^ K) :
    (∀ q, stR R e q ≠ 0 → tgtQ (3 * 2 ^ j) (bq e) (stR R e) q < 2 ^ K) ∧
    (∀ q q', stR R e q ≠ 0 → stR R e q' ≠ 0 →
      tgtQ (3 * 2 ^ j) (bq e) (stR R e) q = tgtQ (3 * 2 ^ j) (bq e) (stR R e) q' → q = q') ∧
    (∀ q, (stR R e q = 2 ∨ stR R e q = 3) → ∃ ht : tgtQ (3 * 2 ^ j) (bq e) (stR R e) q < 3 * 2 ^ j,
      tabG R e ⟨_, ht⟩ = some q) ∧
    (∀ q, stR R e q = 1 → ∃ hk : tgtQ (3 * 2 ^ j) (bq e) (stR R e) q - 3 * 2 ^ j < m₁,
      3 * 2 ^ j ≤ tgtQ (3 * 2 ^ j) (bq e) (stR R e) q ∧
      stsG (m₁ := m₁) R e ⟨_, hk⟩ = some q) := by
  classical
  set st := stR R e with hst
  have hle : ∀ q, st q ≤ 3 := stR_le3 e R
  have hheld : ∀ q, (st q = 2 ∨ st q = 3) → ∃ v r, held (bq e) st q v ∧ v < 2 ^ j ∧ r < 3 ∧
      r = rk (fun q' => held (bq e) st q' v) q ∧ tgtQ (3 * 2 ^ j) (bq e) st q = 3 * v + r := by
    intro q hq
    have hv : ∃ v, held (bq e) st q v ∧
        tgtQ (3 * 2 ^ j) (bq e) st q = 3 * v + rk (fun q' => held (bq e) st q' v) q := by
      rcases hq with h | h
      · exact ⟨bq e q 0, Or.inl ⟨h, rfl⟩, by unfold tgtQ; rw [if_pos h]⟩
      · exact ⟨bq e q 1, Or.inr ⟨h, rfl⟩, by unfold tgtQ; rw [if_neg (by omega), if_pos h]⟩
    obtain ⟨v, hv1, hv2⟩ := hv
    refine ⟨v, _, hv1, (held_real e R q v hv1).2, ?_, rfl, hv2⟩
    exact lt_of_lt_of_le (rk_lt _ q hv1) (hold_le3 e R v)
  have hact : ∀ q, st q = 1 → tgtQ (3 * 2 ^ j) (bq e) st q = 3 * 2 ^ j + rk (fun q' => st q' = 1) q ∧
      rk (fun q' => st q' = 1) q < m₁ := by
    intro q hq
    refine ⟨by unfold tgtQ; rw [if_neg (by omega), if_neg (by omega), if_pos hq], ?_⟩
    exact lt_of_lt_of_le (rk_lt _ q hq) hm
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro q hq
    by_cases h1 : st q = 1
    · obtain ⟨e1, e2⟩ := hact q h1; rw [e1]; omega
    · obtain ⟨v, r, -, hv, hr, -, he⟩ := hheld q (by have := hle q; omega)
      rw [he]; omega
  · intro q q' hq hq' h
    by_cases h1 : st q = 1 <;> by_cases h1' : st q' = 1
    · obtain ⟨e1, -⟩ := hact q h1; obtain ⟨e1', -⟩ := hact q' h1'
      rw [e1, e1'] at h
      exact rk_inj (fun q' => st q' = 1) q q' h1 h1' (by omega)
    · obtain ⟨e1, -⟩ := hact q h1
      obtain ⟨v, r, -, hv, hr, -, he⟩ := hheld q' (by have := hle q'; omega)
      rw [e1, he] at h; omega
    · obtain ⟨e1, -⟩ := hact q' h1'
      obtain ⟨v, r, -, hv, hr, -, he⟩ := hheld q (by have := hle q; omega)
      rw [e1, he] at h; omega
    · obtain ⟨v, r, hh, hv, hr, hrk, he⟩ := hheld q (by have := hle q; omega)
      obtain ⟨v', r', hh', hv', hr', hrk', he'⟩ := hheld q' (by have := hle q'; omega)
      rw [he, he'] at h
      have hvv : v = v' := by omega
      have hrr : r = r' := by omega
      subst hvv
      exact rk_inj _ q q' hh hh' (by rw [← hrk, ← hrk', hrr])
  · intro q hq
    obtain ⟨v, r, hh, hv, hr, hrk, he⟩ := hheld q hq
    have ht : tgtQ (3 * 2 ^ j) (bq e) st q < 3 * 2 ^ j := by rw [he]; omega
    refine ⟨ht, ?_⟩
    unfold tabG
    have hd : (tgtQ (3 * 2 ^ j) (bq e) st q) / 3 = v := by rw [he]; omega
    have hmd : (tgtQ (3 * 2 ^ j) (bq e) st q) % 3 = r := by rw [he]; omega
    simp only [hd, hmd]
    exact pick_unique _ q ⟨hh, hrk.symm⟩ (fun q' hq' => rk_inj _ q' q hq'.1 hh (by rw [hq'.2, hrk]))
  · intro q hq
    obtain ⟨e1, e2⟩ := hact q hq
    have hk : tgtQ (3 * 2 ^ j) (bq e) st q - 3 * 2 ^ j < m₁ := by rw [e1]; omega
    refine ⟨hk, by rw [e1]; omega, ?_⟩
    unfold stsG
    have : tgtQ (3 * 2 ^ j) (bq e) st q - 3 * 2 ^ j = rk (fun q' => st q' = 1) q := by rw [e1]; omega
    simp only [this]
    exact pick_unique _ q ⟨hq, rfl⟩ (fun q' hq' => rk_inj _ q' q hq'.1 hq hq'.2)
end SmallX.PTgt
end
section
set_option autoImplicit false
namespace SmallX.PGPipe
open OblivCircuit OptCompactLib SmallX.Pack SmallX.PORP SmallX.PSort SmallX.PScan SmallX.PGC
open SmallX.PPeel SmallX.PRank SmallX.PSP SmallX.PDum SmallX.PPair SmallX.PRoute OblivRAMLib.CkPeel
variable {w : ℕ}
noncomputable def gC (z β K base sc : ℕ) (hsc : ∀ u, sc ≠ base + u) (R S0 : ℕ) : Circuit (Word w) :=
  roundsC z β K base sc hsc R ++ rankC z β K base sc hsc S0 ++ freeC z β K base sc hsc ++
    rkC z β K base sc hsc ++ pairC z β K base sc hsc ++ posC z β K base
theorem g_wr {K : ℕ} (z β base sc : ℕ) (hsc : ∀ u, sc ≠ base + u) (R S0 : ℕ) (hβ1 : 1 ≤ β)
    (hβK : β ≤ K + 1) (hbw : z * 8 * 2 ^ β ≤ w) (hKz : 2 ^ (K + 1) < 2 ^ z) (hZ8 : 8 ≤ 2 ^ z)
    (bn : Fin (2 ^ K) → Fin 2 → ℕ) (P st0 : Fin (2 ^ K) → ℕ) (hbn : ∀ q t, bn q t < 2 ^ z)
    (hPK : ∀ q, P q < 2 ^ K) (hPi : ∀ q q', P q = P q' → q = q') (hst0 : ∀ q, st0 q ≤ 3)
    (htg : ∀ q, iter bn R st0 q ≠ 0 → tgtQ S0 bn (iter bn R st0) q < 2 ^ K)
    (hreal : ∀ q q', iter bn R st0 q ≠ 0 → iter bn R st0 q' ≠ 0 →
      tgtQ S0 bn (iter bn R st0) q = tgtQ S0 bn (iter bn R st0) q' → q = q')
    (mem : ℕ → Word w) (hm : mem sc = Word.zero w) :
    ∃ σ : Equiv.Perm (Fin (2 ^ (K + 1))), (∀ p : Fin (2 ^ (K + 1)), p.val < 2 ^ K →
        (σ p).val % 2 = 0 ∧ P (qOf (σ p)) = p.val) ∧
      runD (gC (w := w) z β K base sc hsc R S0)
        (wrF (z * 8) (2 ^ β) base (2 ^ (K + 1)) (fun x => pk z 6 (recR bn P st0 x)) mem) =
      wrF (z * 8) (2 ^ β) base (2 ^ (K + 1))
        (fun p => pk z 6 (recG (iter bn R st0) (tgtQ S0 bn (iter bn R st0)) P (σ p))) mem := by
  set st := iter bn R st0 with hst
  set tg := tgtQ S0 bn st with htgd
  have hzK : K + 1 < z := (Nat.pow_lt_pow_iff_right (by norm_num)).1 hKz
  have hKZ : 2 ^ K < 2 ^ z := lt_of_le_of_lt (Nat.pow_le_pow_right (by norm_num) (by omega)) hKz
  have hPZ : ∀ q, P q < 2 ^ z := fun q => lt_trans (hPK q) hKZ
  have hle : ∀ q, st q ≤ 3 := iter_le3 bn st0 hst0 R
  have htgK : ∀ q, tg q < 2 ^ K := by
    intro q
    by_cases h : st q = 0
    · have : tg q = 0 := by
        simp only [htgd]; unfold tgtQ; rw [if_neg (by omega), if_neg (by omega), if_neg (by omega)]
      rw [this]; exact Nat.two_pow_pos K
    · exact htg q h
  have htgZ : ∀ q, tg q < 2 ^ z := fun q => lt_trans (htgK q) hKZ
  obtain ⟨σ, hσ, hpos⟩ := pos_wr st tg P z β base hβK hbw hKz hZ8 hle htgZ hPK hPi htgK mem
  refine ⟨σ, hσ, ?_⟩
  unfold gC
  rw [runD_append, runD_append, runD_append, runD_append, runD_append,
    rounds_wr z β base sc hsc hβ1 hβK hbw hKz bn P st0 hbn hPZ hst0 mem hm R,
    rank_wr z β base sc hsc S0 hβ1 hβK hbw hKz bn P _ hbn hPZ hle mem hm, recT_eq,
    free_wr st tg P z β base sc hsc hβK hbw hKz hZ8 hle htgZ hPZ htg hreal mem hm,
    rk_wr st tg P z β base sc hsc hβK hbw hKz hZ8 hle htgZ hPZ mem hm,
    pair_wr st tg P z β base sc hsc hβ1 hβK hbw hKz hZ8 hle htgZ hPZ htg hreal mem hm, hpos]
end SmallX.PGPipe
end
section
set_option autoImplicit false
namespace SmallX.PORP
open OblivCircuit OptCompactLib SmallX.Pack SmallX.PSort
variable {w : ℕ}
local instance instInhWPORP4 : Inhabited (Word w) := ⟨⟨0, Nat.two_pow_pos w⟩⟩
def AddrOK (β sc base K : ℕ) (c : Circuit (Word w)) : Prop :=
  ∀ g ∈ c, ∀ i, g.addr i = sc ∨ ∃ u, u * 2 ^ β < 2 ^ K ∧ g.addr i = base + u
theorem addrOK_append {β sc base K : ℕ} {c₁ c₂ : Circuit (Word w)} (h₁ : AddrOK β sc base K c₁)
    (h₂ : AddrOK β sc base K c₂) : AddrOK β sc base K (c₁ ++ c₂) := by
  intro g hg; rcases List.mem_append.1 hg with h | h
  · exact h₁ g h
  · exact h₂ g h
theorem markFrom_props (b B base sc c0 : ℕ) (hB : 0 < B) (hsc : ∀ u, sc ≠ base + u) :
    ∀ (n u : ℕ), ∀ g ∈ markFrom (w := w) b B base sc c0 hB hsc u n,
      g.k = 2 ∧ g.m ≤ (n * B) ^ B ∧ ∀ i, g.addr i = sc ∨ ∃ t, u ≤ t ∧ t < u + n ∧ g.addr i = base + t
  | 0, u, g, hg => by simp [markFrom] at hg
  | n + 1, u, g, hg => by
    simp only [markFrom, List.mem_cons] at hg
    rcases hg with rfl | hg
    · refine ⟨rfl, ?_, ?_⟩
      · exact Nat.descFactorial_le_pow _ _
      · intro i
        show [sc, base + u].get i = sc ∨ _
        fin_cases i
        · left; rfl
        · right; exact ⟨u, le_refl _, by omega, rfl⟩
    · obtain ⟨h1, h2, h3⟩ := markFrom_props b B base sc c0 hB hsc n (u + 1) g hg
      refine ⟨h1, le_trans h2 (Nat.pow_le_pow_left (by nlinarith) _), fun i => ?_⟩
      rcases h3 i with h | ⟨t, ht1, ht2, ht3⟩
      · exact Or.inl h
      · exact Or.inr ⟨t, by omega, by omega, ht3⟩
theorem markFrom_cost (b B base sc c0 : ℕ) (hB : 0 < B) (hsc : ∀ u, sc ≠ base + u) :
    ∀ (n u : ℕ), Circuit.cost (markFrom (w := w) b B base sc c0 hB hsc u n) = 2 * n
  | 0, u => rfl
  | n + 1, u => by
    simp only [markFrom]
    rw [show Circuit.cost (mkGate b B base sc c0 hsc u ((n + 1) * B) _ ::
      markFrom (w := w) b B base sc c0 hB hsc (u + 1) n) =
      2 + Circuit.cost (markFrom (w := w) b B base sc c0 hB hsc (u + 1) n) from rfl,
      markFrom_cost b B base sc c0 hB hsc n (u + 1)]
    ring
theorem zeroC_props (sc : ℕ) : ∀ g ∈ zeroC (w := w) sc, g.k = 1 ∧ g.m = 1 ∧ ∀ i, g.addr i = sc := by
  intro g hg
  simp only [zeroC, opC, List.mem_singleton] at hg
  subst hg
  refine ⟨rfl, rfl, fun i => ?_⟩
  show [sc].get i = sc
  fin_cases i; rfl
theorem baseC_props (b B base : ℕ) : ∀ g ∈ baseC (w := w) b B base,
    g.k = 1 ∧ g.m = B.factorial ∧ ∀ i, g.addr i = base := by
  intro g hg
  simp only [baseC, List.mem_singleton] at hg
  subst hg
  refine ⟨rfl, rfl, fun i => ?_⟩
  show [base].get i = base
  fin_cases i; rfl
theorem fact_le (B β : ℕ) (hB : B = 2 ^ β) : B.factorial ≤ 2 ^ (β * B) := by
  calc B.factorial ≤ B ^ B := Nat.factorial_le_pow B
    _ = 2 ^ (β * B) := by rw [hB, ← pow_mul]
theorem porp_props (b β sc : ℕ) : ∀ (k : ℕ), β ≤ k → ∀ (base : ℕ) (hsc : ∀ u, sc ≠ base + u),
    (∀ g ∈ porpC (w := w) b β sc k base hsc, g.k ≤ 2 ∧ g.m ≤ 2 ^ (k * 2 ^ β)) ∧
    AddrOK (w := w) β sc base k (porpC b β sc k base hsc) ∧
    Circuit.cost (porpC (w := w) b β sc k base hsc) ≤ 2 * 2 ^ (k - β) * (k + 1) ^ 3
  | 0, hβ, base, hsc => by
    obtain rfl : β = 0 := by omega
    simp only [porpC]
    refine ⟨fun g hg => ?_, fun g hg i => ?_, ?_⟩
    · obtain ⟨h1, h2, _⟩ := baseC_props b _ base g hg
      rw [h1, h2]; simp
    · obtain ⟨_, _, h3⟩ := baseC_props b _ base g hg
      right; exact ⟨0, by simp, by rw [h3]; rfl⟩
    · show Circuit.cost (baseC b (2 ^ 0) base) ≤ _
      simp [baseC, Circuit.cost, rgate]
  | k + 1, hβ, base, hsc => by
    by_cases hk : k + 1 ≤ β
    · obtain rfl : β = k + 1 := by omega
      simp only [porpC, if_pos hk]
      refine ⟨fun g hg => ?_, fun g hg i => ?_, ?_⟩
      · obtain ⟨h1, h2, _⟩ := baseC_props b _ base g hg
        rw [h1, h2]; exact ⟨by norm_num, fact_le _ _ rfl⟩
      · obtain ⟨_, _, h3⟩ := baseC_props b _ base g hg
        right; exact ⟨0, by simp, by rw [h3]; rfl⟩
      · simp only [baseC, Circuit.cost, rgate, List.map_cons, List.map_nil, List.sum_cons,
          List.sum_nil, List.length_cons, List.length_nil]
        simp only [List.length_singleton, add_zero]
        exact Nat.succ_le_of_lt (by positivity)
    simp only [porpC, if_neg hk]
    set B := 2 ^ β with hBdef
    have hB : 0 < B := Nat.two_pow_pos β
    have hW' : 2 ^ (k + 1 - β) = 2 * 2 ^ (k - β) := by
      rw [← pow_succ']; congr 1; omega
    have hN' : 2 ^ (k + 1) = 2 ^ (k + 1 - β) * B := pow_split β (k + 1) (by omega)
    have hn : 2 ^ k = 2 ^ (k - β) * B := pow_split β k (by omega)
    obtain ⟨a1, d1, c1⟩ := porp_props b β sc k (by omega) base hsc
    obtain ⟨a2, d2, c2⟩ := porp_props b β sc k (by omega) (base + 2 ^ (k - β)) (hsc_shift hsc _)
    have hmk := markFrom_props (w := w) b B base sc (2 ^ k) hB hsc (2 ^ (k + 1 - β)) 0
    have hz := zeroC_props (w := w) sc
    have hkk : 2 ^ (k * B) ≤ 2 ^ ((k + 1) * B) :=
      Nat.pow_le_pow_right (by norm_num) (Nat.mul_le_mul_right _ (by omega))
    refine ⟨fun g hg => ?_, ?_, ?_⟩
    · simp only [markC, List.mem_append, or_assoc] at hg
      rcases hg with hg | hg | hg | hg | hg
      · obtain ⟨h1, h2, _⟩ := hmk g hg
        refine ⟨by omega, le_trans h2 ?_⟩
        rw [← hN', ← pow_mul]
      · obtain ⟨h1, h2, _⟩ := hz g hg; exact ⟨by omega, by rw [h2]; exact Nat.one_le_two_pow⟩
      · exact ⟨psort_arity b β (k + 1) base g hg, by rw [psort_det b β (k + 1) base g hg]; exact Nat.one_le_two_pow⟩
      · exact ⟨(a1 g hg).1, le_trans (a1 g hg).2 hkk⟩
      · exact ⟨(a2 g hg).1, le_trans (a2 g hg).2 hkk⟩
    · refine addrOK_append (addrOK_append (addrOK_append (addrOK_append ?_ ?_) ?_) ?_) ?_
      · intro g hg i
        rcases (hmk g hg).2.2 i with h | ⟨t, _, ht2, ht3⟩
        · exact Or.inl h
        · right; refine ⟨t, ?_, ht3⟩
          rw [hN']; exact (Nat.mul_lt_mul_right hB).2 (by omega)
      · intro g hg i; exact Or.inl ((hz g hg).2.2 i)
      · intro g hg i; right; exact psort_addr b β (k + 1) base g hg i
      · intro g hg i
        rcases d1 g hg i with h | ⟨u, hu1, hu2⟩
        · exact Or.inl h
        · right; exact ⟨u, by rw [pow_succ]; omega, hu2⟩
      · intro g hg i
        rcases d2 g hg i with h | ⟨u, hu1, hu2⟩
        · exact Or.inl h
        · right; refine ⟨2 ^ (k - β) + u, ?_, by rw [hu2]; ring⟩
          rw [Nat.add_mul, ← hn, pow_succ]; omega
    · simp only [markC, cost_append]
      rw [markFrom_cost]
      have hzc : Circuit.cost (zeroC (w := w) sc) = 1 := by simp [zeroC, cost_opC]
      rw [hzc]
      have hps := psort_cost (w := w) b β (k + 1) base
      rw [show k + 1 - β = k - β + 1 by omega, pow_succ] at hps hW' ⊢
      have key : ∀ X ps d1 d2 : ℕ, 1 ≤ X → ps ≤ 2 * (X * 2 * (k + 1 + 1) ^ 2) →
          d1 ≤ 2 * X * (k + 1) ^ 3 → d2 ≤ 2 * X * (k + 1) ^ 3 →
          2 * (X * 2) + 1 + ps + d1 + d2 ≤ 2 * (X * 2) * (k + 1 + 1) ^ 3 := by
        intro X ps d1 d2 hX h1 h2 h3
        have hk3 : 3 + 2 * (k + 2) ^ 2 + 2 * (k + 1) ^ 3 ≤ 2 * (k + 2) ^ 3 := by nlinarith
        nlinarith
      exact key _ _ _ _ Nat.one_le_two_pow hps c1 c2
end SmallX.PORP
end
section
set_option autoImplicit false
namespace SmallX.PGCost
open OblivCircuit OptCompactLib SmallX.Pack SmallX.PORP SmallX.PSort SmallX.PScan SmallX.PGC
open SmallX.PPeel SmallX.PRank SmallX.PSP SmallX.PDum SmallX.PPair SmallX.PRoute SmallX.PGPipe
variable {w : ℕ}
def Res (β sc base E C : ℕ) (c : Circuit (Word w)) : Prop :=
  Circuit.Deterministic c ∧ Circuit.MaxArity c 2 ∧ AddrOK β sc base E c ∧ Circuit.cost c ≤ C
theorem res_append {β sc base E C₁ C₂ : ℕ} {c₁ c₂ : Circuit (Word w)} (h₁ : Res β sc base E C₁ c₁)
    (h₂ : Res β sc base E C₂ c₂) : Res β sc base E (C₁ + C₂) (c₁ ++ c₂) :=
  ⟨det_append h₁.1 h₂.1, arity_append h₁.2.1 h₂.2.1, addrOK_append h₁.2.2.1 h₂.2.2.1,
    by rw [cost_append]; exact Nat.add_le_add h₁.2.2.2 h₂.2.2.2⟩
theorem res_mono {β sc base E C C' : ℕ} {c : Circuit (Word w)} (h : Res β sc base E C c)
    (hC : C ≤ C') : Res β sc base E C' c := ⟨h.1, h.2.1, h.2.2.1, le_trans h.2.2.2 hC⟩
theorem res_nil (β sc base E : ℕ) : Res β sc base E 0 ([] : Circuit (Word w)) :=
  ⟨det_nil, arity_nil 2, fun g hg => by simp at hg, by simp [Circuit.cost]⟩
def uU (β E : ℕ) : ℕ := 2 ^ (E - β) * (E + 1) ^ 2
theorem W_le_U (β E : ℕ) : 2 ^ (E - β) ≤ uU β E := by
  unfold uU; exact Nat.le_mul_of_pos_right _ (by positivity)
theorem one_le_U (β E : ℕ) : 1 ≤ uU β E := le_trans Nat.one_le_two_pow (W_le_U β E)
theorem lt_of_W {β E u : ℕ} (hβ : β ≤ E) (hu : u < 2 ^ (E - β)) : u * 2 ^ β < 2 ^ E := by
  have : 2 ^ E = 2 ^ (E - β) * 2 ^ β := by rw [← pow_add]; congr 1; omega
  rw [this]; exact Nat.mul_lt_mul_of_pos_right hu (Nat.two_pow_pos β)
theorem res_map (b β sc base E : ℕ) (hβ : β ≤ E) (f : ℕ → ℕ → ℕ) :
    Res β sc base E (uU β E) (mapC (w := w) b (2 ^ β) base f (2 ^ (E - β))) := by
  refine ⟨mapC_det _ _ _ _ _, fun g hg => le_trans (mapC_arity _ _ _ _ _ g hg) (by norm_num),
    fun g hg i => ?_, by rw [mapC_cost]; exact W_le_U β E⟩
  obtain ⟨u, hu, he⟩ := mapC_addr b (2 ^ β) base f _ g hg i
  exact Or.inr ⟨u, lt_of_W hβ hu, he⟩
theorem res_sort (b β sc base E : ℕ) :
    Res β sc base E (2 * uU β E) (psortC (w := w) b β E base) :=
  ⟨psort_det _ _ _ _, psort_arity _ _ _ _, fun g hg i => Or.inr (psort_addr b β E base g hg i),
    by unfold uU; exact psort_cost _ _ _ _⟩
theorem res_wscan (b β sc base E : ℕ) (hβ : β ≤ E) (hsc : ∀ u, sc ≠ base + u) (h : WStep) :
    Res β sc base E (3 * uU β E) (wscanC (w := w) b (2 ^ β) sc base hsc h (2 ^ (E - β))) := by
  refine ⟨wscan_det _ _ _ _ _ _ _, wscan_arity _ _ _ _ _ _ _, fun g hg i => ?_, ?_⟩
  · rcases wscan_addr b (2 ^ β) sc base hsc h _ g hg i with h1 | ⟨u, hu, he⟩
    · exact Or.inl h1
    · exact Or.inr ⟨u, lt_of_W hβ hu, he⟩
  · rw [wscan_cost]; have := W_le_U β E; have := one_le_U β E; omega
theorem res_escan (b β sc base E : ℕ) (hβ : β ≤ E) (hsc : ∀ u, sc ≠ base + u)
    (g : ℕ → ℕ → ℕ × ℕ) :
    Res β sc base E (3 * uU β E) (escanC (w := w) b (2 ^ β) sc base hsc g (2 ^ (E - β))) :=
  res_wscan b β sc base E hβ hsc _
theorem res_lmap (b β sc base E : ℕ) (hβ : β ≤ E) (hsc : ∀ u, sc ≠ base + u)
    (F : (ℕ → ℕ) → ℕ → ℕ) :
    Res β sc base E (3 * uU β E) (lmapC (w := w) b (2 ^ β) sc base hsc F (2 ^ (E - β))) :=
  res_wscan b β sc base E hβ hsc _
theorem res_gc (z β E base sc : ℕ) (hβ : β ≤ E) (hsc : ∀ u, sc ≠ base + u) (kk : (ℕ → ℕ) → ℕ)
    (act : (ℕ → ℕ) → Bool) (cf : ℕ) :
    Res β sc base E (9 * uU β E) (gcC (w := w) z β E base sc hsc kk act cf) := by
  unfold gcC
  refine res_mono (res_append (res_append (res_append (res_append
    (res_map _ β sc base E hβ _) (res_sort _ β sc base E)) (res_escan _ β sc base E hβ hsc _))
    (res_sort _ β sc base E)) (res_map _ β sc base E hβ _)) (by omega)
theorem res_so (z β E base sc : ℕ) (hβ : β ≤ E) (kk : (ℕ → ℕ) → ℕ) :
    Res β sc base E (4 * uU β E) (soC (w := w) z β E base kk) := by
  unfold soC
  exact res_mono (res_append (res_append (res_map _ β sc base E hβ _) (res_sort _ β sc base E))
    (res_map _ β sc base E hβ _)) (by omega)
theorem res_sp (z β E base sc : ℕ) (hβ : β ≤ E) (kk : (ℕ → ℕ) → ℕ) (mid : Circuit (Word w))
    (C : ℕ) (hmid : Res β sc base E C mid) :
    Res β sc base E (6 * uU β E + C) (spC (w := w) z β E base kk mid) := by
  unfold spC
  exact res_mono (res_append (res_append (res_append (res_append (res_map _ β sc base E hβ _)
    (res_sort _ β sc base E)) hmid) (res_sort _ β sc base E)) (res_map _ β sc base E hβ _))
    (by omega)
variable (z β K base sc : ℕ) (hsc : ∀ u, sc ≠ base + u) (hβ : β ≤ K + 1)
include hβ
theorem res_round :
    Res β sc base (K + 1) (21 * uU β (K + 1)) (roundC (w := w) z β K base sc hsc) := by
  unfold roundC
  exact res_mono (res_append (res_append (res_gc z β (K + 1) base sc hβ hsc _ _ _)
    (res_gc z β (K + 1) base sc hβ hsc _ _ _)) (res_lmap _ β sc base (K + 1) hβ hsc _)) (by omega)
theorem res_rounds : ∀ R,
    Res β sc base (K + 1) (21 * R * uU β (K + 1)) (roundsC (w := w) z β K base sc hsc R)
  | 0 => by simpa [roundsC] using res_nil (w := w) β sc base (K + 1)
  | R + 1 => by
    unfold roundsC
    exact res_mono (res_append (res_rounds R) (res_round z β K base sc hsc hβ))
      (by rw [show 21 * (R + 1) = 21 * R + 21 by ring, Nat.add_mul])
theorem res_rank (S0 : ℕ) :
    Res β sc base (K + 1) (21 * uU β (K + 1)) (rankC (w := w) z β K base sc hsc S0) := by
  unfold rankC
  exact res_mono (res_append (res_append (res_gc z β (K + 1) base sc hβ hsc _ _ _)
    (res_gc z β (K + 1) base sc hβ hsc _ _ _)) (res_lmap _ β sc base (K + 1) hβ hsc _)) (by omega)
theorem res_free :
    Res β sc base (K + 1) (10 * uU β (K + 1)) (freeC (w := w) z β K base sc hsc) := by
  unfold freeC
  exact res_mono (res_append (res_gc z β (K + 1) base sc hβ hsc _ _ _)
    (res_map _ β sc base (K + 1) hβ _)) (by omega)
theorem res_rk :
    Res β sc base (K + 1) (18 * uU β (K + 1)) (rkC (w := w) z β K base sc hsc) := by
  unfold rkC
  exact res_mono (res_append (res_gc z β (K + 1) base sc hβ hsc _ _ _)
    (res_gc z β (K + 1) base sc hβ hsc _ _ _)) (by omega)
theorem res_pair :
    Res β sc base (K + 1) (9 * uU β (K + 1)) (pairC (w := w) z β K base sc hsc) := by
  unfold pairC
  exact res_mono (res_sp z β (K + 1) base sc hβ _ _ _ (res_lmap _ β sc base (K + 1) hβ hsc _))
    (by omega)
theorem res_pos :
    Res β sc base (K + 1) (4 * uU β (K + 1)) (posC (w := w) z β K base) := by
  unfold posC
  exact res_so z β (K + 1) base sc hβ _
theorem gC_res (R S0 : ℕ) :
    Res β sc base (K + 1) (21 * R * uU β (K + 1) + 62 * uU β (K + 1))
      (gC (w := w) z β K base sc hsc R S0) := by
  unfold gC
  exact res_mono (res_append (res_append (res_append (res_append (res_append
    (res_rounds z β K base sc hsc hβ R) (res_rank z β K base sc hsc hβ S0))
    (res_free z β K base sc hsc hβ)) (res_rk z β K base sc hsc hβ))
    (res_pair z β K base sc hsc hβ)) (res_pos z β K base sc hβ)) (by omega)
end SmallX.PGCost
end
section
set_option autoImplicit false
namespace SmallX.PDbl
open OblivCircuit OptCompactLib SmallX.Pack SmallX.PORP SmallX.PSort SmallX.PScan SmallX.PGC
open SmallX.PPeel
variable {w : ℕ}
theorem pk_two (b : ℕ) (g : ℕ → ℕ) : pk b 2 g = g 0 % 2 ^ b + (g 1 % 2 ^ b) * 2 ^ b := by
  simp [pk]
theorem pk_dbl (b : ℕ) : ∀ (B : ℕ) (f : ℕ → ℕ),
    pk (2 * b) B (fun r => pk b 2 (fun t => f (2 * r + t))) = pk b (2 * B) f
  | 0, f => by simp [pk]
  | B + 1, f => by
    have ih := pk_dbl b B f
    have e2 : 2 * (B + 1) = 2 * B + 1 + 1 := by ring
    rw [e2]
    show pk (2 * b) B _ + (pk b 2 (fun t => f (2 * B + t)) % 2 ^ (2 * b)) * 2 ^ (2 * b * B) =
      pk b (2 * B) f + (f (2 * B) % 2 ^ b) * 2 ^ (b * (2 * B)) + (f (2 * B + 1) % 2 ^ b) * 2 ^ (b * (2 * B + 1))
    rw [ih]
    have hlt : pk b 2 (fun t => f (2 * B + t)) < 2 ^ (2 * b) := by
      have := pk_lt b 2 (fun t => f (2 * B + t)); rwa [mul_comm b 2] at this
    rw [Nat.mod_eq_of_lt hlt, pk_two]
    simp only [add_zero]
    have p1 : 2 ^ (2 * b * B) = 2 ^ (b * (2 * B)) := by congr 1; ring
    have p2 : 2 ^ (b * (2 * B + 1)) = 2 ^ b * 2 ^ (b * (2 * B)) := by rw [← pow_add]; congr 1; ring
    rw [p1, p2]; ring
def pairV {N N2 : ℕ} (b : ℕ) (v : Fin N2 → ℕ) : Fin N → ℕ :=
  fun q => pk b 2 (fun t => vx v (2 * q.val + t))
theorem dbl_wrF (b B base N N2 : ℕ) (hN2 : N2 = 2 * N) (v : Fin N2 → ℕ) (mem : ℕ → Word w) :
    wrF (2 * b) B base N (pairV b v) mem = wrF b (2 * B) base N2 v mem := by
  funext x
  unfold wrF
  have hc : (base ≤ x ∧ (x - base) * B < N) ↔ (base ≤ x ∧ (x - base) * (2 * B) < N2) := by
    constructor
    · rintro ⟨h1, h2⟩; refine ⟨h1, ?_⟩; rw [hN2]; nlinarith
    · rintro ⟨h1, h2⟩; refine ⟨h1, ?_⟩; rw [hN2] at h2; nlinarith
  by_cases h : base ≤ x ∧ (x - base) * B < N
  · rw [if_pos h, if_pos (hc.1 h)]
    congr 2
    rw [← pk_dbl]
    apply pk_congr
    intro r hr
    by_cases hr2 : (x - base) * B + r < N
    · rw [dif_pos ⟨hr, hr2⟩]
      unfold pairV
      apply pk_congr
      intro t ht
      have h3 : 2 * r + t < 2 * B ∧ (x - base) * (2 * B) + (2 * r + t) < N2 := by
        constructor
        · omega
        · rw [hN2]; nlinarith
      rw [dif_pos h3]
      unfold vx
      rw [dif_pos (by rw [hN2]; nlinarith)]
      congr 2; ring
    · rw [dif_neg (fun h' => hr2 h'.2)]
      rw [pk_two]
      have hd2 : (x - base) * (2 * B) = 2 * ((x - base) * B) := by ring
      rw [dif_neg (fun h' => by rw [hN2] at h'; omega),
        dif_neg (fun h' => by rw [hN2] at h'; omega)]
      simp
  · rw [if_neg h, if_neg (fun h' => h (hc.2 h'))]
def fld0 (z : ℕ) : ℕ → ℕ → ℕ := fun e x => pk z 6 (Function.update (fun i => ent z x i) 0 e)
noncomputable def fld0C (z β K base : ℕ) : Circuit (Word w) :=
  mapC (z * 8) (2 ^ β) base (fld0 z) (2 ^ (K + 1 - β))
def hr {K : ℕ} (z : ℕ) (bb : Fin (2 ^ K) → ℕ → ℕ) (st : Fin (2 ^ K) → ℕ) (p : Fin (2 ^ K)) (t : ℕ) : ℕ :=
  pk z 6 (mk6 0 (bb p t) (st p) 0 0 p.val)
theorem pk6_eq (z : ℕ) (f g : ℕ → ℕ) (h : ∀ i < 6, f i % 2 ^ z = g i % 2 ^ z) : pk z 6 f = pk z 6 g := by
  simp only [pk]
  rw [h 0 (by norm_num), h 1 (by norm_num), h 2 (by norm_num), h 3 (by norm_num), h 4 (by norm_num),
    h 5 (by norm_num)]
theorem fld0_hr {K : ℕ} (z : ℕ) (bb : Fin (2 ^ K) → ℕ → ℕ) (st : Fin (2 ^ K) → ℕ) (π : Equiv.Perm (Fin (2 ^ K)))
    (x : Fin (2 ^ (K + 1))) :
    fld0 z x.val (hr z bb st (π (qOf x)) (tOf x).val) =
      pk z 6 (recR (fun q t => bb (π q) t.val) (fun q => (π q).val) (fun q => st (π q)) x) := by
  unfold fld0 hr recR
  apply pk6_eq
  intro i hi
  by_cases h0 : i = 0
  · subst h0; simp [mk6]
  · rw [Function.update_of_ne h0, ent_pk _ _ _ _ hi, Nat.mod_mod]
    simp only [mk6, if_neg h0]
theorem hr_lt {K : ℕ} (z : ℕ) (bb : Fin (2 ^ K) → ℕ → ℕ) (st : Fin (2 ^ K) → ℕ) (p : Fin (2 ^ K)) (t : ℕ) :
    hr z bb st p t < 2 ^ (z * 6) := pk_lt z 6 _
theorem pair_lt (z : ℕ) (hz : 1 ≤ z) (g : ℕ → ℕ) (hg : ∀ t, g t < 2 ^ (z * 6)) :
    pk (z * 8) 2 g < 2 ^ (2 * (z * 8) - 1) := by
  rw [pk_two]
  have h0 : g 0 % 2 ^ (z * 8) < 2 ^ (z * 8) := Nat.mod_lt _ (Nat.two_pow_pos _)
  have h1 : g 1 % 2 ^ (z * 8) < 2 ^ (z * 6) := lt_of_le_of_lt (Nat.mod_le _ _) (hg 1)
  have e : 2 ^ (2 * (z * 8) - 1) = 2 ^ (z * 8) * 2 ^ (z * 8 - 1) := by
    rw [← pow_add]; congr 1; omega
  have h6 : 2 ^ (z * 6) + 1 ≤ 2 ^ (z * 8 - 1) := by
    have : 2 ^ (z * 6) < 2 ^ (z * 8 - 1) := Nat.pow_lt_pow_right (by norm_num) (by omega)
    omega
  rw [e]
  have : (g 1 % 2 ^ (z * 8) + 1) * 2 ^ (z * 8) ≤ 2 ^ (z * 8 - 1) * 2 ^ (z * 8) :=
    Nat.mul_le_mul_right _ (by omega)
  nlinarith
theorem orp_map_law (z β K base sc : ℕ) (hsc : ∀ u, sc ≠ base + u) (hz : 1 ≤ z) (hβ1 : 1 ≤ β)
    (hβK : β ≤ K + 1) (hKw : K < w) (hbw : z * 8 * 2 ^ β ≤ w) (bb : Fin (2 ^ K) → ℕ → ℕ)
    (st : Fin (2 ^ K) → ℕ) (mem : ℕ → Word w) (hm : mem sc = Word.zero w) :
    PerfORAM.RunD (porpC (2 * (z * 8)) (β - 1) sc K base hsc ++ fld0C z β K base)
      (wrF (2 * (z * 8)) (2 ^ (β - 1)) base (2 ^ K) (fun p => pk (z * 8) 2 (hr z bb st p)) mem) =
    (PMF.uniformOfFintype (Equiv.Perm (Fin (2 ^ K)))).map (fun π =>
      wrF (z * 8) (2 ^ β) base (2 ^ (K + 1)) (fun x => pk z 6
        (recR (fun q t => bb (π q) t.val) (fun q => (π q).val) (fun q => st (π q)) x)) mem) := by
  have hB2 : 2 * 2 ^ (β - 1) = 2 ^ β := by rw [← pow_succ']; congr 1; omega
  have hbw' : 2 * (z * 8) * 2 ^ (β - 1) ≤ w := by rw [mul_comm 2, mul_assoc, hB2]; exact hbw
  rw [PerfORAM.RunD_append, porp_law (2 * (z * 8)) (β - 1) sc (by omega) hbw' K (by omega) hKw base hsc _ mem hm,
    PMF.bind_map]
  rw [← PMF.bind_pure_comp]
  congr 1; funext π
  simp only [Function.comp_apply]
  set v' : Fin (2 ^ (K + 1)) → ℕ := fun x => hr z bb st (π (qOf x)) (tOf x).val with hv'
  have hpair : (fun e => low (2 * (z * 8)) (pk (z * 8) 2 (hr z bb st (π e)))) = pairV (z * 8) v' := by
    funext q
    unfold low
    rw [Nat.mod_eq_of_lt (pair_lt z hz _ (fun t => hr_lt z bb st _ t))]
    unfold pairV
    apply pk_congr
    intro t ht
    have hx : 2 * q.val + t < 2 ^ (K + 1) := by have := q.2; rw [pow_succ]; omega
    unfold vx; rw [dif_pos hx]
    simp only [hv']
    have e1 : qOf (⟨2 * q.val + t, hx⟩ : Fin (2 ^ (K + 1))) = q := Fin.ext (by simp [qOf]; omega)
    have e2 : (tOf (⟨2 * q.val + t, hx⟩ : Fin (2 ^ (K + 1)))).val = t := by simp [tOf]; omega
    rw [e1, e2]
  rw [hpair, dbl_wrF (z * 8) (2 ^ (β - 1)) base (2 ^ K) (2 ^ (K + 1)) (by ring) v' mem, hB2]
  unfold fld0C
  apply PerfORAM.RunD_det
  intro t
  rw [run_eq_runD _ (mapC_det _ _ _ _ _), map_wr (z * 8) (2 ^ β) base (2 ^ (K + 1)) (2 ^ (K + 1 - β))
    (Nat.two_pow_pos β) hbw (by rw [← pow_add]; congr 1; omega) _ v'
    (fun x => lt_of_lt_of_le (hr_lt z bb st _ _) (Nat.pow_le_pow_right (by norm_num) (by omega))) mem]
  congr 1; funext x
  exact fld0_hr z bb st π x
theorem orp_res (z β K base sc : ℕ) (hsc : ∀ u, sc ≠ base + u) (hβ1 : 1 ≤ β) (hβK : β ≤ K + 1) :
    (∀ g ∈ porpC (w := w) (2 * (z * 8)) (β - 1) sc K base hsc ++ fld0C z β K base,
      g.k ≤ 2 ∧ g.m ≤ 2 ^ (K * 2 ^ (β - 1))) ∧
    AddrOK (w := w) β sc base (K + 1) (porpC (2 * (z * 8)) (β - 1) sc K base hsc ++ fld0C z β K base) ∧
    Circuit.cost (porpC (w := w) (2 * (z * 8)) (β - 1) sc K base hsc ++ fld0C z β K base) ≤
      2 * 2 ^ (K + 1 - β) * (K + 1) ^ 3 + 2 ^ (K + 1 - β) := by
  obtain ⟨h1, h2, h3⟩ := porp_props (w := w) (2 * (z * 8)) (β - 1) sc K (by omega) base hsc
  have hfr := SmallX.PGCost.res_map (w := w) (z * 8) β sc base (K + 1) hβK (fld0 z)
  have eK : K - (β - 1) = K + 1 - β := by omega
  refine ⟨fun g hg => ?_, fun g hg i => ?_, ?_⟩
  · rcases List.mem_append.1 hg with hg | hg
    · exact h1 g hg
    · exact ⟨le_trans (hfr.2.1 g hg) le_rfl, by rw [hfr.1 g hg]; exact Nat.one_le_two_pow⟩
  · rcases List.mem_append.1 hg with hg | hg
    · rcases h2 g hg i with h | ⟨u, hu, he⟩
      · exact Or.inl h
      · right; refine ⟨u, ?_, he⟩
        have e1 : 2 ^ β = 2 * 2 ^ (β - 1) := by rw [← pow_succ']; congr 1; omega
        rw [e1, pow_succ]; nlinarith
    · exact hfr.2.2.1 g hg i
  · rw [cost_append]
    unfold fld0C; rw [mapC_cost, ← eK]
    exact Nat.add_le_add_right h3 _
end SmallX.PDbl
end
section
namespace OblivRAMLib2.ScanHT2
open OblivRAM OblivHT OblivRAMLib
variable {w : ℕ}
abbrev Rg (w : ℕ) := Regs w 960
def iP : Fin (960 + 3) := 3
def iI : Fin (960 + 3) := 4
def iV0 : Fin (960 + 3) := 5
def iV1 : Fin (960 + 3) := 6
def iV2 : Fin (960 + 3) := 7
def iF : Fin (960 + 3) := 8
def iA : Fin (960 + 3) := 9
def one (w : ℕ) : Word w := Word.ofNat w 1
def two (w : ℕ) : Word w := Word.ofNat w 2
def mt (r : Rg w) : Prop := r iV0 = one w ∧ r iV1 = r 1 ∧ r 2 = one w
instance instFlatX13 (r : Rg w) : Decidable (mt r) := by unfold mt; infer_instance
def afterW (r : Rg w) : Rg w :=
  Function.update (Function.update (Function.update (Function.update r
    iF (if mt r then one w else r iF)) iA (if mt r then r iV2 else r iA))
    iI (Word.ofNat w ((r iI).val + 1))) iP (Word.zero w)
def finL (r : Rg w) : Rg w :=
  Function.update (Function.update (Function.update (Function.update (Function.update
    (Function.update r 0 (if r iF = one w then one w else Word.zero w)) 1 (r iA)) 2 (two w))
    iP (Word.zero w)) iI (Word.zero w)) iF (Word.zero w)
def rd (r : Rg w) (i : Fin (960 + 3)) (p : ℕ) (v : Word w) : Rg w :=
  Function.update (Function.update r i v) iP (Word.ofNat w p)
def scanHT (w n : ℕ) : Machine w 960 where
  step r :=
    if r 2 = two w then .halt
    else if r 0 = one w then
      if (r iP).val = 0 then
        if (r iI).val < n then .read (3 * (r iI).val) (rd r iV0 1)
        else .sample 1 Nat.one_pos (fun _ => finL r)
      else if (r iP).val = 1 then .read (3 * (r iI).val + 1) (rd r iV1 2)
      else if (r iP).val = 2 then .read (3 * (r iI).val + 2) (rd r iV2 3)
      else .write (3 * (r iI).val) (if mt r then Word.zero w else r iV0) (afterW r)
    else .sample 1 Nat.one_pos (fun _ => Function.update r 2 (two w))
def elemTrace (i : ℕ) : Trace := [(false, 3 * i), (false, 3 * i + 1), (false, 3 * i + 2), (true, 3 * i)]
def scanTr (n : ℕ) : Trace := (List.range n).flatMap elemTrace
theorem scanTr_length (n : ℕ) : (scanTr n).length = 4 * n := by
  unfold scanTr
  induction n with
  | zero => simp
  | succ n ih => simp [List.range_succ, List.flatMap_append, elemTrace] at ih ⊢; omega
theorem ofNat_val {a : ℕ} (h : a < 2 ^ w) : (Word.ofNat w a).val = a := Nat.mod_eq_of_lt h
theorem ofNat_ne {a b : ℕ} (ha : a < 2 ^ w) (hb : b < 2 ^ w) (h : a ≠ b) :
    Word.ofNat w a ≠ Word.ofNat w b := by
  intro h'; apply h; have := congrArg Fin.val h'; rwa [ofNat_val ha, ofNat_val hb] at this
theorem zero_eq_ofNat : Word.zero w = Word.ofNat w 0 := by ext; simp [Word.ofNat, Word.zero]
section words
variable (hw : 2 ≤ w)
include hw
theorem lt_pow {a : ℕ} (ha : a < 4) : a < 2 ^ w :=
  lt_of_lt_of_le ha (by calc 4 = 2 ^ 2 := by norm_num
    _ ≤ 2 ^ w := Nat.pow_le_pow_right (by norm_num) hw)
theorem one_ne_zero' : one w ≠ Word.zero w := by
  rw [zero_eq_ofNat]; exact ofNat_ne (lt_pow hw (by norm_num)) (lt_pow hw (by norm_num)) (by norm_num)
theorem two_ne_zero' : two w ≠ Word.zero w := by
  rw [zero_eq_ofNat]; exact ofNat_ne (lt_pow hw (by norm_num)) (lt_pow hw (by norm_num)) (by norm_num)
theorem two_ne_one : two w ≠ one w :=
  ofNat_ne (lt_pow hw (by norm_num)) (lt_pow hw (by norm_num)) (by norm_num)
theorem lookupCmd_2_ne_two (kq : Option (Word w)) : lookupCmd kq 2 ≠ two w := by
  cases kq with
  | none => simp only [lookupCmd]; exact fun h => two_ne_zero' hw (by simpa using h.symm)
  | some k => simp only [lookupCmd]; exact fun h => two_ne_one hw (by simpa [one] using h.symm)
theorem lookupCmd_0 (kq : Option (Word w)) : lookupCmd kq 0 = one w := by
  cases kq <;> simp [lookupCmd, one]
theorem mt_iff (kq : Option (Word w)) (u x : Elem w) (hux : u = none ∨ u = x) :
    (encElem u 0 = one w ∧ encElem x 1 = lookupCmd kq 1 ∧ lookupCmd kq 2 = one w) ↔
      ∃ k v, kq = some k ∧ u = some (k, v) := by
  cases kq with
  | none =>
    simp only [lookupCmd, reduceCtorEq, false_and, exists_const, iff_false, not_and]
    intro _ _ h; exact one_ne_zero' hw (by simpa using h.symm)
  | some k =>
    rcases hux with rfl | rfl
    · simp only [encElem, reduceCtorEq, and_false, exists_const, iff_false, not_and]
      intro h; exact absurd h.symm (one_ne_zero' hw)
    · rcases u with _ | ⟨k', v'⟩
      · simp only [encElem, reduceCtorEq, and_false, exists_const, iff_false, not_and]
        intro h; exact absurd h.symm (one_ne_zero' hw)
      · simp [encElem, lookupCmd, one]
end words
def Mt {n : ℕ} (kq : Option (Word w)) (U : Fin n → Elem w) (i : Fin n) : Prop :=
  ∃ k v, kq = some k ∧ U i = some (k, v)
noncomputable def U' {n : ℕ} (kq : Option (Word w)) (U : Fin n → Elem w) : Fin n → Elem w := by
  classical exact fun i => if Mt kq U i then none else U i
def MemInv {n : ℕ} (X U : Fin n → Elem w) (m : Mem w) : Prop :=
  ∀ i : Fin n, m (3 * i) = encElem (U i) 0 ∧ m (3 * i + 1) = encElem (X i) 1 ∧
    m (3 * i + 2) = encElem (X i) 2
def Sub {n : ℕ} (U X : Fin n → Elem w) : Prop := ∀ i, U i = none ∨ U i = X i
def body (p : Rg w × Mem w) : Rg w × Mem w :=
  let i := (p.1 iI).val
  let r1 := rd p.1 iV0 1 (p.2 (3 * i))
  let r2 := rd r1 iV1 2 (p.2 (3 * i + 1))
  let r3 := rd r2 iV2 3 (p.2 (3 * i + 2))
  (afterW r3, Function.update p.2 (3 * i) (if mt r3 then Word.zero w else r3 iV0))
def st (p : Rg w × Mem w) : ℕ → Rg w × Mem w
  | 0 => p
  | j + 1 => body (st p j)
theorem low_ne {i : Fin (960 + 3)} (hi : i.val < 3) (j : Fin (960 + 3)) (hj : 3 ≤ j.val) : i ≠ j := by
  intro h; subst h; omega
@[simp] theorem rd_low (r : Rg w) (i : Fin (960 + 3)) (p : ℕ) (v : Word w) (x : Fin (960 + 3))
    (hx : x.val < 3) (hi : 3 ≤ i.val) : rd r i p v x = r x := by
  simp only [rd]
  rw [Function.update_of_ne (low_ne hx iP (by simp [iP])), Function.update_of_ne (low_ne hx i hi)]
@[simp] theorem afterW_low (r : Rg w) (x : Fin (960 + 3)) (hx : x.val < 3) : afterW r x = r x := by
  simp only [afterW]
  rw [Function.update_of_ne (low_ne hx iP (by simp [iP])), Function.update_of_ne (low_ne hx iI (by simp [iI])),
    Function.update_of_ne (low_ne hx iA (by simp [iA])), Function.update_of_ne (low_ne hx iF (by simp [iF]))]
section loop
variable {n : ℕ} (hw : 2 ≤ w) (hn : n < 2 ^ w) (kq : Option (Word w)) (r : Rg w) (m : Mem w)
  (X U : Fin n → Elem w)
include hw hn
theorem setIn_low' (i : Fin (960 + 3)) (hi : i.val < 3) :
    setIn r (lookupCmd kq) i = lookupCmd kq ⟨i, hi⟩ := by simp [setIn, hi]
theorem inv (hP : r iP = Word.zero w) (hI : r iI = Word.zero w) (hF : r iF = Word.zero w)
    (hm : MemInv X U m) (hs : Sub U X) :
    ∀ j ≤ n,
      (∀ i : Fin (960 + 3), i.val < 3 → (st (setIn r (lookupCmd kq), m) j).1 i = setIn r (lookupCmd kq) i) ∧
      (st (setIn r (lookupCmd kq), m) j).1 iP = Word.zero w ∧
      (st (setIn r (lookupCmd kq), m) j).1 iI = Word.ofNat w j ∧
      ((st (setIn r (lookupCmd kq), m) j).1 iF = one w ∨ (st (setIn r (lookupCmd kq), m) j).1 iF = Word.zero w) ∧
      ((st (setIn r (lookupCmd kq), m) j).1 iF = one w ↔ ∃ i : Fin n, i.val < j ∧ Mt kq U i) ∧
      ((st (setIn r (lookupCmd kq), m) j).1 iF = one w →
        ∃ i : Fin n, i.val < j ∧ ∃ k, kq = some k ∧ U i = some (k, (st (setIn r (lookupCmd kq), m) j).1 iA)) ∧
      (∀ i : Fin n, (st (setIn r (lookupCmd kq), m) j).2 (3 * i) =
        encElem (if i.val < j then U' kq U i else U i) 0) ∧
      (∀ a, a % 3 ≠ 0 → (st (setIn r (lookupCmd kq), m) j).2 a = m a) := by
  intro j
  induction j with
  | zero =>
    intro _
    have hlow : ∀ x : Fin (960 + 3), 3 ≤ x.val → setIn r (lookupCmd kq) x = r x := by
      intro x hx; simp [setIn]; omega
    refine ⟨fun i _ => rfl, ?_, ?_, ?_, ?_, ?_, ?_, fun _ _ => rfl⟩
    · show setIn r (lookupCmd kq) iP = _; rw [hlow iP (by simp [iP]), hP]
    · show setIn r (lookupCmd kq) iI = _; rw [hlow iI (by simp [iI]), hI, zero_eq_ofNat]
    · right; show setIn r (lookupCmd kq) iF = _; rw [hlow iF (by simp [iF]), hF]
    · show setIn r (lookupCmd kq) iF = _ ↔ _
      rw [hlow iF (by simp [iF]), hF]
      constructor
      · intro h; exact absurd h.symm (one_ne_zero' hw)
      · rintro ⟨_, h, _⟩; exact absurd h (Nat.not_lt_zero _)
    · show setIn r (lookupCmd kq) iF = _ → _
      rw [hlow iF (by simp [iF]), hF]; intro h; exact absurd h.symm (one_ne_zero' hw)
    · intro i; simp [st, (hm i).1]
  | succ j ih =>
    intro hj
    obtain ⟨h0, hP', hI', hF01, hFiff, hFA, hmf, hmo⟩ := ih (by omega)
    set p := st (setIn r (lookupCmd kq), m) j with hp
    rw [show st (setIn r (lookupCmd kq), m) (j + 1) = body p from rfl]
    have hjv : (p.1 iI).val = j := by rw [hI']; exact ofNat_val (by omega)
    have hjn : j < n := by omega
    set jj : Fin n := ⟨j, hjn⟩
    have e0 : p.2 (3 * j) = encElem (U jj) 0 := by
      have := hmf jj; simp only [jj, lt_irrefl, if_false] at this; exact this
    have e1 : p.2 (3 * j + 1) = encElem (X jj) 1 := by
      rw [hmo _ (by omega)]; exact (hm jj).2.1
    have e2 : p.2 (3 * j + 2) = encElem (X jj) 2 := by
      rw [hmo _ (by omega)]; exact (hm jj).2.2
    set r3 := rd (rd (rd p.1 iV0 1 (p.2 (3 * j))) iV1 2 (p.2 (3 * j + 1))) iV2 3 (p.2 (3 * j + 2))
      with hr3
    have hbody : body p = (afterW r3, Function.update p.2 (3 * j)
        (if mt r3 then Word.zero w else r3 iV0)) := by
      simp only [body, hjv, hr3]
    rw [hbody]
    have r3V0 : r3 iV0 = encElem (U jj) 0 := by rw [← e0]; simp [hr3, rd, iV0, iV1, iV2, iP]
    have r3V1 : r3 iV1 = encElem (X jj) 1 := by rw [← e1]; simp [hr3, rd, iV1, iV2, iP]
    have r3V2 : r3 iV2 = encElem (X jj) 2 := by rw [← e2]; simp [hr3, rd, iV2, iP]
    have r31 : r3 1 = lookupCmd kq 1 := by
      rw [hr3, rd_low _ iV2 _ _ 1 (by decide) (by simp [iV2]), rd_low _ iV1 _ _ 1 (by decide) (by simp [iV1]),
        rd_low _ iV0 _ _ 1 (by decide) (by simp [iV0])]
      rw [h0 1 (by decide), setIn_low' hw hn kq r 1 (by decide)]; rfl
    have r32 : r3 2 = lookupCmd kq 2 := by
      rw [hr3, rd_low _ iV2 _ _ 2 (by decide) (by simp [iV2]), rd_low _ iV1 _ _ 2 (by decide) (by simp [iV1]),
        rd_low _ iV0 _ _ 2 (by decide) (by simp [iV0])]
      rw [h0 2 (by decide), setIn_low' hw hn kq r 2 (by decide)]; rfl
    have hmt : mt r3 ↔ Mt kq U jj := by
      unfold mt; rw [r3V0, r3V1, r31, r32]; exact mt_iff hw kq (U jj) (X jj) (hs jj)
    have r3F : r3 iF = p.1 iF := by simp [hr3, rd, iF, iV0, iV1, iV2, iP]
    have r3A : r3 iA = p.1 iA := by simp [hr3, rd, iA, iV0, iV1, iV2, iP]
    have r3I : r3 iI = p.1 iI := by simp [hr3, rd, iI, iV0, iV1, iV2, iP]
    have aF : afterW r3 iF = if mt r3 then one w else p.1 iF := by
      simp only [afterW]
      rw [Function.update_of_ne (by decide : iF ≠ iP), Function.update_of_ne (by decide : iF ≠ iI),
        Function.update_of_ne (by decide : iF ≠ iA), Function.update_self, r3F]
    have aA : afterW r3 iA = if mt r3 then encElem (X jj) 2 else p.1 iA := by
      simp only [afterW]
      rw [Function.update_of_ne (by decide : iA ≠ iP), Function.update_of_ne (by decide : iA ≠ iI),
        Function.update_self, r3A, r3V2]
    have aI : afterW r3 iI = Word.ofNat w (j + 1) := by
      simp only [afterW]
      rw [Function.update_of_ne (by decide : iI ≠ iP), Function.update_self, r3I, hjv]
    dsimp only
    refine ⟨fun i hi => ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · rw [afterW_low _ i hi, hr3, rd_low _ iV2 _ _ i hi (by simp [iV2]), rd_low _ iV1 _ _ i hi (by simp [iV1]),
        rd_low _ iV0 _ _ i hi (by simp [iV0]), h0 i hi]
    · simp [afterW]
    · exact aI
    · rw [aF]; split_ifs
      · left; rfl
      · exact hF01
    · rw [aF]
      by_cases hm3 : mt r3
      · rw [if_pos hm3]
        simp only [true_iff]; exact ⟨jj, by simp [jj], hmt.mp hm3⟩
      · rw [if_neg hm3, hFiff]
        constructor
        · rintro ⟨i, hi, hM⟩; exact ⟨i, by omega, hM⟩
        · rintro ⟨i, hi, hM⟩
          refine ⟨i, ?_, hM⟩
          rcases Nat.lt_succ_iff_lt_or_eq.mp hi with hi | hi
          · exact hi
          · exfalso; apply hm3; apply hmt.mpr
            have : i = jj := Fin.ext hi
            rw [← this]; exact hM
    · rw [aF, aA]
      by_cases hm3 : mt r3
      · rw [if_pos hm3, if_pos hm3]; intro _
        obtain ⟨k, v, hk, hU⟩ := hmt.mp hm3
        refine ⟨jj, by simp [jj], k, hk, ?_⟩
        rcases hs jj with h | h
        · rw [h] at hU; cases hU
        · rw [hU] at h ⊢; rw [← h]; simp [encElem]
      · rw [if_neg hm3, if_neg hm3]; intro h
        obtain ⟨i, hi, hk⟩ := hFA h
        exact ⟨i, by omega, hk⟩
    · intro i
      by_cases hij : (i : ℕ) = j
      · have hi' : i = jj := Fin.ext hij
        rw [hij, Function.update_self, hi']
        simp only [jj, show j < j + 1 by omega, if_true, U']
        by_cases hM : Mt kq U jj
        · rw [if_pos (hmt.mpr hM), if_pos hM]; simp [encElem]
        · rw [if_neg (fun h => hM (hmt.mp h)), if_neg hM, r3V0]
      · rw [Function.update_of_ne (by omega), hmf i]
        have : (i : ℕ) < j ↔ (i : ℕ) < j + 1 := by omega
        simp only [this]
    · intro a ha
      rw [Function.update_of_ne (by omega), hmo a ha]
end loop
section steps
variable {n : ℕ} (r : Rg w)
theorem step_halt (h2 : r 2 = two w) : (scanHT w n).step r = .halt := by simp [scanHT, h2]
theorem step_other (h2 : r 2 ≠ two w) (h0 : r 0 ≠ one w) :
    (scanHT w n).step r = .sample 1 Nat.one_pos (fun _ => Function.update r 2 (two w)) := by
  simp [scanHT, h2, h0]
variable (h2 : r 2 ≠ two w) (h0 : r 0 = one w)
include h2 h0
theorem step_r0 (hP : (r iP).val = 0) (hlt : (r iI).val < n) :
    (scanHT w n).step r = .read (3 * (r iI).val) (rd r iV0 1) := by
  simp only [scanHT]; rw [if_neg h2, if_pos h0, if_pos hP, if_pos hlt]
theorem step_fin (hP : (r iP).val = 0) (hlt : ¬ (r iI).val < n) :
    (scanHT w n).step r = .sample 1 Nat.one_pos (fun _ => finL r) := by
  simp only [scanHT]; rw [if_neg h2, if_pos h0, if_pos hP, if_neg hlt]
theorem step_r1 (hP : (r iP).val = 1) (i : ℕ) (hI : (r iI).val = i) :
    (scanHT w n).step r = .read (3 * i + 1) (rd r iV1 2) := by
  simp only [scanHT]; rw [if_neg h2, if_pos h0, if_neg (by omega), if_pos hP, hI]
theorem step_r2 (hP : (r iP).val = 2) (i : ℕ) (hI : (r iI).val = i) :
    (scanHT w n).step r = .read (3 * i + 2) (rd r iV2 3) := by
  simp only [scanHT]; rw [if_neg h2, if_pos h0, if_neg (by omega), if_neg (by omega), if_pos hP, hI]
theorem step_w (hP : (r iP).val = 3) (i : ℕ) (hI : (r iI).val = i) :
    (scanHT w n).step r = .write (3 * i) (if mt r then Word.zero w else r iV0) (afterW r) := by
  simp only [scanHT]
  rw [if_neg h2, if_pos h0, if_neg (by omega), if_neg (by omega), if_neg (by omega), hI]
end steps
@[simp] theorem rd_P (r : Rg w) (i : Fin (960 + 3)) (p : ℕ) (v : Word w) :
    rd r i p v iP = Word.ofNat w p := by simp [rd]
theorem rd_I (r : Rg w) (i : Fin (960 + 3)) (p : ℕ) (v : Word w) (hi : i ≠ iI) :
    rd r i p v iI = r iI := by
  simp only [rd]; rw [Function.update_of_ne (by decide : iI ≠ iP), Function.update_of_ne hi.symm]
section lookup
variable {n : ℕ} (hw : 2 ≤ w) (hn : n < 2 ^ w)
include hw hn
theorem body_exec (O : Oracle w) (p : Rg w × Mem w) (j : ℕ) (hj : j < n)
    (h2 : p.1 2 ≠ two w) (h0 : p.1 0 = one w) (hP : p.1 iP = Word.zero w) (hI : (p.1 iI).val = j) :
    DetExec (scanHT w n) O p.1 p.2 (body p).1 (body p).2 (elemTrace j) 4 := by
  set i := (p.1 iI).val with hi
  set r1 := rd p.1 iV0 1 (p.2 (3 * i))
  set r2 := rd r1 iV1 2 (p.2 (3 * i + 1))
  set r3 := rd r2 iV2 3 (p.2 (3 * i + 2))
  have hPv : (p.1 iP).val = 0 := by rw [hP]; rfl
  have s1 := step_r0 p.1 h2 h0 (n := n) hPv (by omega)
  have l1 : ∀ x : Fin (960 + 3), x.val < 3 → r1 x = p.1 x := fun x hx => rd_low _ _ _ _ x hx (by simp [iV0])
  have l2 : ∀ x : Fin (960 + 3), x.val < 3 → r2 x = p.1 x := fun x hx =>
    (rd_low _ _ _ _ x hx (by simp [iV1])).trans (l1 x hx)
  have l3 : ∀ x : Fin (960 + 3), x.val < 3 → r3 x = p.1 x := fun x hx =>
    (rd_low _ _ _ _ x hx (by simp [iV2])).trans (l2 x hx)
  have I1 : (r1 iI).val = i := by simp only [r1]; rw [rd_I p.1 iV0 1 _ (by decide)]
  have I2 : (r2 iI).val = i := by simp only [r2]; rw [rd_I r1 iV1 2 _ (by decide), I1]
  have I3 : (r3 iI).val = i := by simp only [r3]; rw [rd_I r2 iV2 3 _ (by decide), I2]
  have s2 := step_r1 r1 (by rw [l1 2 (by decide)]; exact h2) (by rw [l1 0 (by decide)]; exact h0)
    (n := n) (by simp [r1, ofNat_val (lt_pow hw (show 1 < 4 by norm_num))]) i I1
  have s3 := step_r2 r2 (by rw [l2 2 (by decide)]; exact h2) (by rw [l2 0 (by decide)]; exact h0)
    (n := n) (by simp [r2, ofNat_val (lt_pow hw (show 2 < 4 by norm_num))]) i I2
  have s4 := step_w r3 (by rw [l3 2 (by decide)]; exact h2) (by rw [l3 0 (by decide)]; exact h0)
    (n := n) (by simp [r3, ofNat_val (lt_pow hw (show 3 < 4 by norm_num))]) i I3
  exact (DetExec.read s1 (DetExec.read s2 (DetExec.read s3 (DetExec.write s4 (DetExec.refl _ _))))).cast
    (by simp [elemTrace]; omega) rfl
theorem lookup_run (O : Oracle w) (kq : Option (Word w)) (r : Rg w) (m : Mem w)
    (X U : Fin n → Elem w) (hP : r iP = Word.zero w) (hI : r iI = Word.zero w)
    (hF : r iF = Word.zero w) (hm : MemInv X U m) (hs : Sub U X) :
    ∃ r' m', (scanHT w n).run O (4 * n + 2) (setIn r (lookupCmd kq)) m =
        PMF.pure (some (r', m', scanTr n)) ∧
      r' iP = Word.zero w ∧ r' iI = Word.zero w ∧ r' iF = Word.zero w ∧
      MemInv X (U' kq U) m' ∧
      (answer r' = none ↔ ¬ ∃ i, Mt kq U i) ∧
      (∀ a, answer r' = some a → ∃ i k, kq = some k ∧ U i = some (k, a)) := by
  have hinv := inv hw hn kq r m X U hP hI hF hm hs
  set rs := setIn r (lookupCmd kq)
  have hrs2 : rs 2 ≠ two w := by
    simp only [rs]; rw [setIn_low' hw hn kq r 2 (by decide)]; exact lookupCmd_2_ne_two hw kq
  have hrs0 : rs 0 = one w := by simp only [rs]; rw [setIn_low' hw hn kq r 0 (by decide)]; exact lookupCmd_0 hw kq
  have hloop := DetExec.iter (M := scanHT w n) (O := O) (fun j => (st (rs, m) j).1)
    (fun j => (st (rs, m) j).2) elemTrace 4 n (fun j hj => by
      obtain ⟨h0, hP', hI', -⟩ := hinv j hj.le
      exact body_exec hw hn O (st (rs, m) j) j hj (by rw [h0 2 (by decide)]; exact hrs2)
        (by rw [h0 0 (by decide)]; exact hrs0) hP' (by rw [hI']; exact ofNat_val (by omega)))
  obtain ⟨h0, hP', hI', hF01, hFiff, hFA, hmf, hmo⟩ := hinv n le_rfl
  set pn := st (rs, m) n
  have hfin := step_fin (n := n) pn.1 (by rw [h0 2 (by decide)]; exact hrs2)
    (by rw [h0 0 (by decide)]; exact hrs0) (by rw [hP']; rfl)
    (by rw [hI', ofNat_val hn]; exact lt_irrefl n)
  have hhalt : (scanHT w n).step (finL pn.1) = .halt := step_halt _ (by simp [finL, iP, iI, iF])
  have hex := (hloop.trans (DetExec.skip hfin (DetExec.refl _ _)))
  refine ⟨finL pn.1, pn.2, hex.run_eq hhalt _ (by omega) |>.trans (by simp [scanTr]), ?_, ?_, ?_, ?_, ?_, ?_⟩
  · simp [finL, iP, iI, iF]
  · simp [finL, iP, iI, iF]
  · simp [finL, iP, iI, iF]
  · intro i
    refine ⟨?_, ?_, ?_⟩
    · rw [hmf i, if_pos i.isLt]
    · rw [hmo _ (by omega)]; exact (hm i).2.1
    · rw [hmo _ (by omega)]; exact (hm i).2.2
  · have hans : answer (finL pn.1) = if pn.1 iF = one w then some (pn.1 iA) else none := by
      unfold answer
      have e0 : finL pn.1 0 = if pn.1 iF = one w then one w else Word.zero w := by
        simp [finL, iP, iI, iF]
      have e1 : finL pn.1 1 = pn.1 iA := by simp [finL, iP, iI, iF]
      rw [e0, e1]
      split_ifs with h1 h2 h2
      · rfl
      · exact absurd rfl h2
      · exact absurd h2.symm (one_ne_zero' hw)
      · rfl
    rw [hans]
    by_cases h : pn.1 iF = one w
    · rw [if_pos h]; simp only [reduceCtorEq, false_iff, not_not]
      obtain ⟨i, -, hi⟩ := hFiff.mp h; exact ⟨i, hi⟩
    · rw [if_neg h]; simp only [true_iff]
      rintro ⟨i, hi⟩; exact h (hFiff.mpr ⟨i, i.isLt, hi⟩)
  · intro a ha
    have e0 : finL pn.1 0 = if pn.1 iF = one w then one w else Word.zero w := by
      simp [finL, iP, iI, iF]
    have e1 : finL pn.1 1 = pn.1 iA := by simp [finL, iP, iI, iF]
    unfold answer at ha
    rw [e0, e1] at ha
    by_cases h : pn.1 iF = one w
    · rw [if_pos h] at ha
      have hone : one w = Word.ofNat w 1 := rfl
      rw [if_pos hone] at ha
      obtain ⟨i, -, k, hk, hU⟩ := hFA h
      exact ⟨i, k, hk, (Option.some.inj ha) ▸ hU⟩
    · rw [if_neg h, if_neg (fun h' => one_ne_zero' hw h'.symm)] at ha
      cases ha
end lookup
section func
variable {n : ℕ}
theorem unvisited_some (I : Fin n → Elem w) (Q : List (Option (Word w))) (i : Fin n) (k v : Word w) :
    unvisited I Q i = some (k, v) ↔ I i = some (k, v) ∧ some k ∉ Q := by
  classical
  unfold unvisited
  rcases h : I i with _ | ⟨k', v'⟩
  · simp
  · simp only
    split_ifs with hq
    · simp only [reduceCtorEq, false_iff, not_and, not_not, Option.some.injEq, Prod.mk.injEq]
      rintro ⟨rfl, rfl⟩; exact hq
    · simp only [Option.some.injEq, Prod.mk.injEq, true_and]
      constructor
      · rintro ⟨rfl, rfl⟩; exact ⟨⟨rfl, rfl⟩, hq⟩
      · rintro ⟨⟨rfl, rfl⟩, -⟩; exact ⟨rfl, rfl⟩
theorem unvisited_none_or (I : Fin n → Elem w) (Q : List (Option (Word w))) (i : Fin n) :
    unvisited I Q i = none ∨ unvisited I Q i = I i := by
  classical
  unfold unvisited
  rcases I i with _ | ⟨k', v'⟩
  · simp
  · simp only; split_ifs <;> simp
theorem unvisited_nil (I : Fin n → Elem w) : unvisited I [] = I := by
  classical
  funext i; unfold unvisited; rcases I i with _ | ⟨k', v'⟩ <;> simp
theorem queried_snoc (a : OblivHT.Adversary w n) (h : LHist w) (x : Option (Word w) × Trace) :
    queried a (h ++ [x]) = queried a h ++ [a.next h] := by
  unfold queried
  rw [List.length_append, List.length_singleton, List.range_succ, List.map_append]
  congr 1
  · apply List.map_congr_left
    intro i hi
    rw [List.mem_range] at hi
    rw [List.take_append_of_le_length (by omega)]
  · simp
theorem U'_unvisited (I : Fin n → Elem w) (Q : List (Option (Word w))) (π : Equiv.Perm (Fin n))
    (kq : Option (Word w)) (hkq : ∀ k, kq = some k → some k ∉ Q) :
    U' kq (unvisited I Q ∘ π) = unvisited I (Q ++ [kq]) ∘ π := by
  classical
  funext i
  simp only [U', Function.comp]
  have hM : Mt kq (unvisited I Q ∘ π) i ↔ ∃ k v, kq = some k ∧ I (π i) = some (k, v) := by
    unfold Mt; simp only [Function.comp, unvisited_some]
    constructor
    · rintro ⟨k, v, hk, h, -⟩; exact ⟨k, v, hk, h⟩
    · rintro ⟨k, v, hk, h⟩; exact ⟨k, v, hk, h, hkq k hk⟩
  by_cases hm : Mt kq (unvisited I Q ∘ π) i
  · rw [if_pos hm]
    obtain ⟨k, v, rfl, h⟩ := hM.mp hm
    unfold unvisited; rw [h]; simp
  · rw [if_neg hm]
    unfold unvisited
    rcases h : I (π i) with _ | ⟨k', v'⟩
    · rfl
    · simp only [List.mem_append, List.mem_singleton]
      have : ¬ some k' = kq := by
        rintro rfl; exact hm (hM.mpr ⟨k', v', rfl, h⟩)
      by_cases hq : some k' ∈ Q
      · simp [hq]
      · simp [hq, this]
theorem answer_eq (I : Fin n → Elem w) (hI : DistinctKeys I) (Q : List (Option (Word w)))
    (π : Equiv.Perm (Fin n)) (kq : Option (Word w)) (hkq : ∀ k, kq = some k → some k ∉ Q)
    (ans : Option (Word w))
    (h1 : ans = none ↔ ¬ ∃ i, Mt kq (unvisited I Q ∘ π) i)
    (h2 : ∀ x, ans = some x → ∃ i k, kq = some k ∧ (unvisited I Q ∘ π) i = some (k, x)) :
    ans = idealAnswer I kq := by
  classical
  cases kq with
  | none =>
    simp only [idealAnswer]
    apply h1.mpr
    rintro ⟨i, k, v, hk, -⟩; cases hk
  | some k =>
    simp only [idealAnswer]
    split_ifs with hex
    · have hc := Classical.choose_spec (Classical.choose_spec hex)
      have hne : ans ≠ none := by
        intro hn
        apply h1.mp hn
        obtain ⟨j, v, hj⟩ := hex
        refine ⟨π.symm j, k, v, rfl, ?_⟩
        simp only [Function.comp, Equiv.apply_symm_apply, unvisited_some]
        exact ⟨hj, hkq k rfl⟩
      obtain ⟨x, hx⟩ := Option.ne_none_iff_exists'.mp hne
      obtain ⟨i, k', hk', hU⟩ := h2 x hx
      cases hk'
      simp only [Function.comp, unvisited_some] at hU
      have := hI _ _ _ _ _ hU.1 hc
      have hU1 := hU.1
      rw [this, hc] at hU1
      simp only [Option.some.injEq, Prod.mk.injEq, true_and] at hU1
      rw [hx, hU1]
    · apply h1.mpr
      rintro ⟨i, k', v, hk', hU⟩
      cases hk'
      simp only [Function.comp, unvisited_some] at hU
      exact hex ⟨π i, v, hU.1⟩
end func
section exp
variable {n : ℕ} (hw : 2 ≤ w) (hn : n < 2 ^ w)
include hw hn
def RegInv (r : Rg w) : Prop := r iP = Word.zero w ∧ r iI = Word.zero w ∧ r iF = Word.zero w
theorem other_run (O : Oracle w) (r : Rg w) (m : Mem w) (h2 : r 2 ≠ two w) (h0 : r 0 ≠ one w) :
    (scanHT w n).run O (4 * n + 2) r m = PMF.pure (some (Function.update r 2 (two w), m, [])) :=
  (DetExec.skip (step_other r h2 h0) (DetExec.refl _ _)).run_eq
    (step_halt _ (by simp)) _ (by omega)
theorem build_run (O : Oracle w) (m : Mem w) :
    (scanHT w n).run O (4 * n + 2) (setIn (fun _ => Word.zero w) buildCmd) m =
      PMF.pure (some (Function.update (setIn (fun _ => Word.zero w) buildCmd) 2 (two w), m, [])) := by
  apply other_run hw hn
  · simp only [setIn, buildCmd]; simp; exact (two_ne_zero' hw).symm
  · simp only [setIn, buildCmd]; simp; exact (one_ne_zero' hw).symm
theorem build_regInv : RegInv (Function.update (setIn (fun _ => Word.zero w) buildCmd) 2 (two w)) := by
  refine ⟨?_, ?_, ?_⟩ <;> simp [setIn, iP, iI, iF]
theorem extract_run (O : Oracle w) (r : Rg w) (m : Mem w) :
    (scanHT w n).run O (4 * n + 2) (setIn r extractCmd) m =
      PMF.pure (some (Function.update (setIn r extractCmd) 2 (two w), m, [])) := by
  apply other_run hw hn
  · simp [setIn, extractCmd]; exact (two_ne_zero' hw).symm
  · simp [setIn, extractCmd, one]
    exact ofNat_ne (lt_pow hw (by norm_num)) (lt_pow hw (by norm_num)) (by norm_num)
theorem readArr_eq (X U : Fin n → Elem w) (m : Mem w) (hm : MemInv X U m) (hs : Sub U X) :
    readArr n m = U := by
  funext i
  have h0 : m (3 * i + ((0 : Fin 3) : ℕ)) = encElem (U i) 0 := by simpa using (hm i).1
  have h1 : m (3 * i + ((1 : Fin 3) : ℕ)) = encElem (X i) 1 := by simpa using (hm i).2.1
  have h2 : m (3 * i + ((2 : Fin 3) : ℕ)) = encElem (X i) 2 := by simpa using (hm i).2.2
  unfold readArr decElem
  dsimp only
  simp only [h0, h1, h2]
  have hz : Word.zero w ≠ Word.ofNat w 1 := fun h => one_ne_zero' hw h.symm
  rcases hs i with h | h
  · rw [h]; simp [encElem, hz]
  · rcases hU : U i with _ | ⟨k, v⟩
    · simp [encElem, hz]
    · rw [hU] at h; rw [← h]; simp [encElem]
theorem loadArr_inv (X : Fin n → Elem w) : MemInv X X (loadArr X) := by
  intro i
  have hi := i.isLt
  have key : ∀ j (hj : j < 3), loadArr X (3 * i + j) = encElem (X i) ⟨j, hj⟩ := by
    intro j hj
    simp only [loadArr]
    rw [dif_pos (by omega)]
    have e1 : (⟨(3 * i + j) / 3, by omega⟩ : Fin n) = i := Fin.ext (by simp; omega)
    have e2 : (⟨(3 * i + j) % 3, Nat.mod_lt _ (by norm_num)⟩ : Fin 3) = ⟨j, hj⟩ :=
      Fin.ext (by simp; omega)
    rw [e1, e2]
  exact ⟨key 0 (by norm_num), key 1 (by norm_num), key 2 (by norm_num)⟩
theorem lookups_gen (O : Oracle w) (a : OblivHT.Adversary w n) (X : Fin n → Elem w) :
    ∀ (T : ℕ) (r : Rg w) (m : Mem w) (h : LHist w) (U : Fin n → Elem w),
      RegInv r → MemInv X U m → Sub U X →
      ∃ r' m' L, realLookups (scanHT w n) (4 * n + 2) O a T r m h = PMF.pure (some (r', m', h ++ L)) ∧
        L.length = T ∧ (∀ x ∈ L, x.2 = scanTr n) := by
  intro T
  induction T with
  | zero => intro r m h U _ _ _; exact ⟨r, m, [], by simp [realLookups], rfl, by simp⟩
  | succ T ih =>
    intro r m h U ⟨hP, hI, hF⟩ hm hs
    obtain ⟨r1, m1, hrun, hP1, hI1, hF1, hm1, -, -⟩ :=
      lookup_run hw hn O (a.next h) r m X U hP hI hF hm hs
    have hs1 : Sub (U' (a.next h) U) X := by
      intro i; unfold U'; split_ifs
      · left; rfl
      · exact hs i
    obtain ⟨r2, m2, L, hL, hlen, htr⟩ := ih r1 m1 _ _ ⟨hP1, hI1, hF1⟩ hm1 hs1
    refine ⟨r2, m2, (answer r1, scanTr n) :: L, ?_, by simp [hlen], ?_⟩
    · simp only [realLookups, hrun, PMF.pure_bind]; rw [hL]; simp
    · intro x hx; simp at hx; rcases hx with rfl | hx
      · rfl
      · exact htr x hx
theorem lookups_valid (O : Oracle w) (a : OblivHT.Adversary w n) (ha : Valid a)
    (π : Equiv.Perm (Fin n)) :
    ∀ (T : ℕ) (r : Rg w) (m : Mem w) (h : LHist w),
      RegInv r → MemInv (a.input ∘ π) (unvisited a.input (queried a h) ∘ π) m →
      ∃ r' m', realLookups (scanHT w n) (4 * n + 2) O a T r m h =
          PMF.pure (some (r', m', idealLookups a (fun _ => scanTr n) T h)) ∧
        MemInv (a.input ∘ π)
          (unvisited a.input (queried a (idealLookups a (fun _ => scanTr n) T h)) ∘ π) m' := by
  intro T
  induction T with
  | zero => intro r m h _ hm; exact ⟨r, m, by simp [realLookups, idealLookups], hm⟩
  | succ T ih =>
    intro r m h ⟨hP, hI, hF⟩ hm
    have hs : Sub (unvisited a.input (queried a h) ∘ π) (a.input ∘ π) :=
      fun i => unvisited_none_or _ _ _
    obtain ⟨r1, m1, hrun, hP1, hI1, hF1, hm1, hA1, hA2⟩ :=
      lookup_run hw hn O (a.next h) r m _ _ hP hI hF hm hs
    have hkq : ∀ k, a.next h = some k → some k ∉ queried a h := fun k hk => ha.2 h k hk
    have hans := answer_eq a.input ha.1 (queried a h) π (a.next h) hkq _ hA1 hA2
    rw [U'_unvisited _ _ _ _ hkq] at hm1
    set x := (idealAnswer a.input (a.next h), scanTr n)
    have hq : queried a (h ++ [x]) = queried a h ++ [a.next h] := queried_snoc a h x
    rw [← hq] at hm1
    obtain ⟨r2, m2, hL, hm2⟩ := ih r1 m1 (h ++ [x]) ⟨hP1, hI1, hF1⟩ hm1
    refine ⟨r2, m2, ?_, ?_⟩
    · simp only [realLookups, hrun, PMF.pure_bind]; rw [hans]; exact hL
    · exact hm2
end exp
theorem idealLookups_congr {n : ℕ} (a : OblivHT.Adversary w n) :
    ∀ (T : ℕ) (S S' : ℕ → Trace) (h : LHist w),
      (∀ i, h.length < i → i ≤ h.length + T → S i = S' i) →
        idealLookups a S T h = idealLookups a S' T h := by
  intro T
  induction T with
  | zero => intros; rfl
  | succ T ih =>
    intro S S' h hS
    simp only [idealLookups]
    rw [hS (h.length + 1) (by omega) (by omega)]
    apply ih
    intro i hi1 hi2; simp at hi1 hi2; exact hS i (by omega) (by omega)
theorem simList_getD (x : Trace) (T i : ℕ) :
    (([] : Trace) :: (List.replicate T x ++ [[]])).getD i [] =
      if i = 0 then [] else if i ≤ T then x else [] := by
  rcases i with _ | i
  · simp
  · simp only [List.getD_cons_succ, Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte]
    by_cases h : i < T
    · rw [List.getD_append _ _ _ _ (by simpa using h)]
      simp [List.getD_eq_getElem?_getD, h, show i + 1 ≤ T by omega]
    · rw [List.getD_append_right _ _ _ _ (by simp; omega)]
      simp only [List.length_replicate]
      rcases Nat.lt_or_ge (i - T) 1 with h' | h'
      · have : i - T = 0 := by omega
        rw [this]; simp [show ¬ i + 1 ≤ T by omega]
      · simp [List.getD_eq_getElem?_getD, show ¬ i + 1 ≤ T by omega]
theorem scan_ht (w n : ℕ) (hw : 2 ≤ w) (hn : n < 2 ^ w) :
    HTCost n (scanHT w n) (4 * n + 2) 0 (4 * n) 0 ∧ HTSecure n (scanHT w n) (4 * n + 2) 0 := by
  refine ⟨?_, ?_⟩
  · intro O a T π x hx
    obtain ⟨r2, m2, L, hL, -, htr⟩ := lookups_gen hw hn O a (a.input ∘ π) T
      (Function.update (setIn (fun _ => Word.zero w) buildCmd) 2 (two w)) (loadArr (a.input ∘ π)) []
      (a.input ∘ π) (build_regInv hw hn) (loadArr_inv hw hn _) (fun i => Or.inr rfl)
    simp only [realWith, build_run hw hn, PMF.pure_bind, hL, extract_run hw hn, PMF.pure_map,
      PMF.support_pure, Set.mem_singleton_iff] at hx
    rw [Option.some.injEq] at hx
    subst hx
    refine ⟨by simp, fun p hp => ?_, by simp⟩
    simp only [List.nil_append] at hp
    rw [htr p hp, scanTr_length]; push_cast; rfl
  · refine ⟨fun T => PMF.pure ([] :: (List.replicate T (scanTr n) ++ [[]])), fun a T ha => ?_⟩
    set H := idealLookups a (fun _ => scanTr n) T []
    have hreal : ∀ O π, realWith (scanHT w n) (4 * n + 2) O a T π =
        PMF.pure (some ([], H, unvisited a.input (queried a H) ∘ π, [])) := by
      intro O π
      have h0 : MemInv (a.input ∘ π) (unvisited a.input (queried a []) ∘ π) (loadArr (a.input ∘ π)) := by
        have : queried a ([] : LHist w) = [] := rfl
        rw [this, unvisited_nil]; exact loadArr_inv hw hn _
      obtain ⟨r2, m2, hL, hm2⟩ := lookups_valid hw hn O a ha π T
        (Function.update (setIn (fun _ => Word.zero w) buildCmd) 2 (two w)) _ [] (build_regInv hw hn) h0
      simp only [realWith, build_run hw hn, PMF.pure_bind, hL, extract_run hw hn, PMF.pure_map]
      rw [readArr_eq hw hn _ _ m2 hm2 (fun i => unvisited_none_or _ _ _)]
    apply OblivRAMLib.close_of_eq _ le_rfl
    simp only [OblivHT.realExp, hreal, OblivHT.idealExp, PMF.pure_bind]
    rw [PMF.bind_const]
    have hS : idealLookups a (fun i => (([] : Trace) :: (List.replicate T (scanTr n) ++ [[]])).getD i []) T [] = H := by
      apply idealLookups_congr
      intro i hi1 hi2
      simp at hi1 hi2
      rw [simList_getD, if_neg (by omega), if_pos hi2]
    have g0 : (([] : Trace) :: (List.replicate T (scanTr n) ++ [[]])).getD 0 [] = [] := by simp
    have gT : (([] : Trace) :: (List.replicate T (scanTr n) ++ [[]])).getD (T + 1) [] = [] := by
      rw [simList_getD, if_neg (by omega), if_neg (by omega)]
    rw [hS, g0, gT]
    have hc : (do let a ← PMF.uniformOfFintype (Equiv.Perm (Fin n)); pure ⇑a : PMF (Fin n → Fin n)) =
        (PMF.uniformOfFintype (Equiv.Perm (Fin n))).map (fun a : Equiv.Perm (Fin n) => ⇑a) :=
      PMF.bind_pure_comp _ _
    rw [hc, PMF.map_comp]
    exact PMF.bind_pure_comp _ _
end OblivRAMLib2.ScanHT2
end
section
namespace OblivRAMLib2.CLook4
open OblivRAM OblivHT OblivRAMLib
open OblivRAMLib2.ScanHT2 hiding finL
variable {w : ℕ}
def iB0 : Fin (960 + 3) := 11
def iB1 : Fin (960 + 3) := 12
def iQ : Fin (960 + 3) := 13
def three (w : ℕ) : Word w := Word.ofNat w 3
def four (w : ℕ) : Word w := Word.ofNat w 4
def finL (r : Rg w) : Rg w :=
  Function.update (Function.update (Function.update (Function.update (Function.update
    (Function.update r 0 (if r iF = one w then one w else Word.zero w)) 1 (r iA)) 2 (four w))
    iP (Word.zero w)) iI (Word.zero w)) iF (Word.zero w)
theorem four_ne_one (h4 : 4 < 2 ^ w) : four w ≠ one w :=
  ofNat_ne h4 (by omega) (by norm_num)
theorem four_ne_zero (h4 : 4 < 2 ^ w) : four w ≠ Word.zero w := by
  rw [zero_eq_ofNat]; exact ofNat_ne h4 (by omega) (by norm_num)
structure Lay where
  j : ℕ
  T0 : ℕ
  S0 : ℕ
  SCR : ℕ
  sp : ℕ
def slotBase (L : Lay) (b0 b1 i : ℕ) : ℕ :=
  if i < 3 then L.T0 + 4 * (3 * b0 + i)
  else if i < 6 then (if b1 = b0 then L.SCR + 4 * (i - 3) else L.T0 + 4 * (3 * b1 + (i - 3)))
  else L.S0 + 4 * (i - 6)
def nS (L : Lay) : ℕ := L.sp + 6
def base (L : Lay) (r : Rg w) (i : ℕ) : ℕ := slotBase L (r iB0).val (r iB1).val i
def mtc (r : Rg w) : Prop := r iV0 = one w ∧ r iV1 = r 1 ∧ r iQ = one w
instance instFlatX14 (r : Rg w) : Decidable (mtc r) := by unfold mtc; infer_instance
def afterC (r : Rg w) : Rg w :=
  Function.update (Function.update (Function.update (Function.update r
    iF (if mtc r then one w else r iF)) iA (if mtc r then r iV2 else r iA))
    iI (Word.ofNat w ((r iI).val + 1))) iP (Word.zero w)
def binW (j : ℕ) (b : Fin (2 ^ j)) : Word w := Word.ofNat w b.val
def start (r : Rg w) : Rg w :=
  Function.update (Function.update (Function.update r iQ (r 2)) 2 (three w)) iP (Word.zero w)
def lstep (L : Lay) (r : Rg w) : Op w 960 :=
  if r 2 = three w then
    if (r iP).val = 0 then
      if (r iI).val < nS L then .read (base L r (r iI).val) (rd r iV0 1)
      else .sample 1 Nat.one_pos (fun _ => finL r)
    else if (r iP).val = 1 then .read (base L r (r iI).val + 1) (rd r iV1 2)
    else if (r iP).val = 2 then .read (base L r (r iI).val + 2) (rd r iV2 3)
    else .write (base L r (r iI).val) (if mtc r then Word.zero w else r iV0) (afterC r)
  else if (r iP).val = 0 then
    if r 2 = one w then
      .query (TwoChoice.hp0 (r 1)) (fun x =>
        Function.update (Function.update r iB0 (binW L.j (red w L.j x))) iP (Word.ofNat w 1))
    else .sample (2 ^ L.j) (Nat.two_pow_pos _) (fun b =>
        Function.update (Function.update r iB0 (binW L.j b)) iP (Word.ofNat w 1))
  else if r 2 = one w then
    .query (TwoChoice.hp1 (r 1)) (fun x => start (Function.update r iB1 (binW L.j (red w L.j x))))
  else .sample (2 ^ L.j) (Nat.two_pow_pos _) (fun b => start (Function.update r iB1 (binW L.j b)))
def slotTrace (q : ℕ) : Trace := [(false, q), (false, q + 1), (false, q + 2), (true, q)]
def LT (L : Lay) (b : Fin (2 ^ L.j) × Fin (2 ^ L.j)) : Trace :=
  (List.range (nS L)).flatMap fun i => slotTrace (slotBase L b.1.val b.2.val i)
def bodyC (L : Lay) (p : Rg w × Mem w) : Rg w × Mem w :=
  let i := (p.1 iI).val
  let q := base L p.1 i
  let r1 := rd p.1 iV0 1 (p.2 q)
  let r2 := rd r1 iV1 2 (p.2 (q + 1))
  let r3 := rd r2 iV2 3 (p.2 (q + 2))
  (afterC r3, Function.update p.2 q (if mtc r3 then Word.zero w else r3 iV0))
def stC (L : Lay) (p : Rg w × Mem w) : ℕ → Rg w × Mem w
  | 0 => p
  | j + 1 => bodyC L (stC L p j)
def Fixed (x : Fin (960 + 3)) : Prop := x.val < 3 ∨ x = iB0 ∨ x = iB1 ∨ x = iQ
theorem fixed_ne {x : Fin (960 + 3)} (hx : Fixed x) :
    x ≠ iP ∧ x ≠ iI ∧ x ≠ iV0 ∧ x ≠ iV1 ∧ x ≠ iV2 ∧ x ≠ iF ∧ x ≠ iA := by
  rcases hx with h | rfl | rfl | rfl
  · refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> (intro e; subst e; simp [iP, iI, iV0, iV1, iV2, iF, iA] at h)
  all_goals decide
theorem rd_fixed (r : Rg w) (i : Fin (960 + 3)) (p : ℕ) (v : Word w) (x : Fin (960 + 3))
    (hx : Fixed x) (hi : i ≠ x) : rd r i p v x = r x := by
  simp only [rd]
  rw [Function.update_of_ne (fixed_ne hx).1, Function.update_of_ne hi.symm]
theorem afterC_fixed (r : Rg w) (x : Fin (960 + 3)) (hx : Fixed x) : afterC r x = r x := by
  obtain ⟨h1, h2, -, -, -, h6, h7⟩ := fixed_ne hx
  simp only [afterC]
  rw [Function.update_of_ne h1, Function.update_of_ne h2, Function.update_of_ne h7,
    Function.update_of_ne h6]
section loop
variable (L : Lay) (r0 : Rg w) (m : Mem w)
def q (i : ℕ) : ℕ := base L r0 i
def Mi (i : ℕ) : Prop := m (q L r0 i) = one w ∧ m (q L r0 i + 1) = r0 1 ∧ r0 iQ = one w
def Disj : Prop := ∀ i i' c c', i < nS L → i' < nS L → c < 3 → c' < 3 →
  q L r0 i + c = q L r0 i' + c' → i = i' ∧ c = c'
variable (hw : 2 ≤ w) (hS : nS L < 2 ^ w)
include hw hS
open Classical in
theorem invC (hP : r0 iP = Word.zero w) (hI : r0 iI = Word.zero w) (hF : r0 iF = Word.zero w)
    (hD : Disj L r0) :
    ∀ j ≤ nS L,
      (∀ x, Fixed x → (stC L (r0, m) j).1 x = r0 x) ∧
      (stC L (r0, m) j).1 iP = Word.zero w ∧
      (stC L (r0, m) j).1 iI = Word.ofNat w j ∧
      ((stC L (r0, m) j).1 iF = one w ∨ (stC L (r0, m) j).1 iF = Word.zero w) ∧
      ((stC L (r0, m) j).1 iF = one w ↔ ∃ i < j, Mi L r0 m i) ∧
      ((stC L (r0, m) j).1 iF = one w →
        ∃ i < j, Mi L r0 m i ∧ (stC L (r0, m) j).1 iA = m (q L r0 i + 2)) ∧
      (∀ a, (stC L (r0, m) j).2 a =
        if ∃ i < j, a = q L r0 i ∧ Mi L r0 m i then Word.zero w else m a) := by
  classical
  intro j
  induction j with
  | zero =>
    intro _
    refine ⟨fun _ _ => rfl, hP, by show r0 iI = _; rw [hI, zero_eq_ofNat], Or.inr hF, ?_, ?_, ?_⟩
    · show r0 iF = one w ↔ _
      rw [hF]; constructor
      · intro h; exact absurd h.symm (one_ne_zero' hw)
      · rintro ⟨_, h, _⟩; exact absurd h (Nat.not_lt_zero _)
    · show r0 iF = one w → _
      rw [hF]; intro h; exact absurd h.symm (one_ne_zero' hw)
    · intro a; simp [stC]
  | succ j ih =>
    intro hj
    obtain ⟨hfx, hP', hI', hF01, hFiff, hFA, hmem⟩ := ih (by omega)
    set p := stC L (r0, m) j with hp
    rw [show stC L (r0, m) (j + 1) = bodyC L p from rfl]
    have hjv : (p.1 iI).val = j := by rw [hI']; exact ofNat_val (by omega)
    have hjn : j < nS L := by omega
    have hbase : base L p.1 j = q L r0 j := by
      simp only [base, q, hfx iB0 (Or.inr (Or.inl rfl)), hfx iB1 (Or.inr (Or.inr (Or.inl rfl)))]
    have hcell : ∀ c < 3, p.2 (q L r0 j + c) = m (q L r0 j + c) := by
      intro c hc
      rw [hmem, if_neg]
      rintro ⟨i, hi, he, -⟩
      have := hD i j 0 c (by omega) hjn (by norm_num) hc (by rw [← he]; ring)
      omega
    set qj := q L r0 j
    set r3 := rd (rd (rd p.1 iV0 1 (p.2 qj)) iV1 2 (p.2 (qj + 1))) iV2 3 (p.2 (qj + 2)) with hr3
    have hbody : bodyC L p = (afterC r3, Function.update p.2 qj
        (if mtc r3 then Word.zero w else r3 iV0)) := by
      simp only [bodyC, hjv, hbase, hr3, qj]
    rw [hbody]
    have r3V0 : r3 iV0 = m qj := by
      rw [← (by simpa using hcell 0 (by norm_num) : p.2 qj = m qj)]; simp [hr3, rd, iV0, iV1, iV2, iP]
    have r3V1 : r3 iV1 = m (qj + 1) := by rw [← hcell 1 (by norm_num)]; simp [hr3, rd, iV1, iV2, iP]
    have r3V2 : r3 iV2 = m (qj + 2) := by rw [← hcell 2 (by norm_num)]; simp [hr3, rd, iV2, iP]
    have r3fx : ∀ x, Fixed x → r3 x = r0 x := by
      intro x hx
      obtain ⟨-, -, h3, h4, h5, -, -⟩ := fixed_ne hx
      rw [hr3, rd_fixed _ _ _ _ x hx h5.symm, rd_fixed _ _ _ _ x hx h4.symm,
        rd_fixed _ _ _ _ x hx h3.symm, hfx x hx]
    have hmt : mtc r3 ↔ Mi L r0 m j := by
      unfold mtc Mi
      rw [r3V0, r3V1, r3fx 1 (Or.inl (by decide)), r3fx iQ (Or.inr (Or.inr (Or.inr rfl)))]
    have r3F : r3 iF = p.1 iF := by simp [hr3, rd, iF, iV0, iV1, iV2, iP]
    have r3A : r3 iA = p.1 iA := by simp [hr3, rd, iA, iV0, iV1, iV2, iP]
    have r3I : r3 iI = p.1 iI := by simp [hr3, rd, iI, iV0, iV1, iV2, iP]
    have aF : afterC r3 iF = if mtc r3 then one w else p.1 iF := by
      simp only [afterC]
      rw [Function.update_of_ne (by decide : iF ≠ iP), Function.update_of_ne (by decide : iF ≠ iI),
        Function.update_of_ne (by decide : iF ≠ iA), Function.update_self, r3F]
    have aA : afterC r3 iA = if mtc r3 then m (qj + 2) else p.1 iA := by
      simp only [afterC]
      rw [Function.update_of_ne (by decide : iA ≠ iP), Function.update_of_ne (by decide : iA ≠ iI),
        Function.update_self, r3A, r3V2]
    have aI : afterC r3 iI = Word.ofNat w (j + 1) := by
      simp only [afterC]
      rw [Function.update_of_ne (by decide : iI ≠ iP), Function.update_self, r3I, hjv]
    dsimp only
    refine ⟨fun x hx => (afterC_fixed _ x hx).trans (r3fx x hx), by simp [afterC], aI, ?_, ?_, ?_, ?_⟩
    · rw [aF]; split_ifs
      · left; rfl
      · exact hF01
    · rw [aF]
      by_cases hm3 : mtc r3
      · rw [if_pos hm3]; simp only [true_iff]; exact ⟨j, by omega, hmt.mp hm3⟩
      · rw [if_neg hm3, hFiff]
        constructor
        · rintro ⟨i, hi, hM⟩; exact ⟨i, by omega, hM⟩
        · rintro ⟨i, hi, hM⟩
          refine ⟨i, ?_, hM⟩
          rcases Nat.lt_succ_iff_lt_or_eq.mp hi with hi | hi
          · exact hi
          · exfalso; apply hm3; apply hmt.mpr; rw [← hi]; exact hM
    · rw [aF, aA]
      by_cases hm3 : mtc r3
      · rw [if_pos hm3, if_pos hm3]; intro _; exact ⟨j, by omega, hmt.mp hm3, rfl⟩
      · rw [if_neg hm3, if_neg hm3]; intro h
        obtain ⟨i, hi, hk⟩ := hFA h
        exact ⟨i, by omega, hk⟩
    · intro a
      by_cases ha : a = qj
      · subst ha
        rw [Function.update_self]
        by_cases hM : Mi L r0 m j
        · rw [if_pos (hmt.mpr hM), if_pos ⟨j, by omega, rfl, hM⟩]
        · rw [if_neg (fun h => hM (hmt.mp h)), r3V0, if_neg]
          rintro ⟨i, hi, he, hMi⟩
          have := hD i j 0 0 (by omega) hjn (by norm_num) (by norm_num) (by simpa using he.symm)
          rcases Nat.lt_succ_iff_lt_or_eq.mp hi with hi' | hi'
          · omega
          · rw [hi'] at hMi; exact hM hMi
      · rw [Function.update_of_ne ha, hmem]
        congr 1
        apply propext
        constructor
        · rintro ⟨i, hi, he, hM⟩; exact ⟨i, by omega, he, hM⟩
        · rintro ⟨i, hi, he, hM⟩
          refine ⟨i, ?_, he, hM⟩
          rcases Nat.lt_succ_iff_lt_or_eq.mp hi with hi' | hi'
          · exact hi'
          · exfalso; apply ha; rw [he, hi']
end loop
def r0Of (L : Lay) (r : Rg w) (B0 B1 : Fin (2 ^ L.j)) : Rg w :=
  start (Function.update (Function.update (Function.update r iB0 (binW L.j B0)) iP (Word.ofNat w 1))
    iB1 (binW L.j B1))
theorem binW_val (L : Lay) (hjw : L.j ≤ w) (b : Fin (2 ^ L.j)) : (binW (w := w) L.j b).val = b.val :=
  ofNat_val (lt_of_lt_of_le b.isLt (Nat.pow_le_pow_right (by norm_num) hjw))
theorem r0Of_spec (L : Lay) (hjw : L.j ≤ w) (r : Rg w) (B0 B1 : Fin (2 ^ L.j)) (h0 : r 0 = one w)
    (hI : r iI = Word.zero w) (hF : r iF = Word.zero w) :
    (r0Of L r B0 B1) 0 = one w ∧ (r0Of L r B0 B1) 1 = r 1 ∧ (r0Of L r B0 B1) 2 = three w ∧
    (r0Of L r B0 B1) iP = Word.zero w ∧ (r0Of L r B0 B1) iI = Word.zero w ∧
    (r0Of L r B0 B1) iF = Word.zero w ∧ (r0Of L r B0 B1) iQ = r 2 ∧
    ((r0Of L r B0 B1) iB0).val = B0.val ∧ ((r0Of L r B0 B1) iB1).val = B1.val := by
  have hI' : r 4 = Word.zero w := hI
  have hF' : r 8 = Word.zero w := hF
  simp only [r0Of, start]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · simp [iP, iQ, iB0, iB1, h0]
  · simp [iP, iQ, iB0, iB1]
  · simp [iP, iQ]
  · simp
  · simp [iP, iQ, iB0, iB1, iI, hI']
  · simp [iP, iQ, iB0, iB1, iF, hF']
  · simp [iP, iQ, iB0, iB1]
  · simp [iP, iQ, iB0, iB1, binW_val L hjw]
  · simp [iP, iQ, iB1, binW_val L hjw]
theorem disj_of (L : Lay) (hL1 : L.T0 + 12 * 2 ^ L.j ≤ L.SCR) (hL2 : L.SCR + 12 ≤ L.S0) (r0 : Rg w)
    (hb0 : (r0 iB0).val < 2 ^ L.j) (hb1 : (r0 iB1).val < 2 ^ L.j) : Disj L r0 := by
  intro i i' c c' hi hi' hc hc' he
  simp only [q, base, slotBase] at he
  split_ifs at he <;> omega
section exec
variable (L : Lay) (hw : 2 ≤ w) (h4 : 4 < 2 ^ w) (hS : nS L < 2 ^ w) (M : Machine w 960)
  (hM : ∀ r : Rg w, r 0 = one w → r 2 ≠ four w → r 2 ≠ two w → M.step r = lstep L r)
include hw h4 hS hM
theorem three_ne_two : three w ≠ four w :=
  ofNat_ne (lt_pow hw (by norm_num)) h4 (by norm_num)
theorem three_ne_one : three w ≠ one w :=
  ofNat_ne (lt_pow hw (by norm_num)) (lt_pow hw (by norm_num)) (by norm_num)
theorem bodyC_exec (O : Oracle w) (p : Rg w × Mem w) (j : ℕ) (hj : j < nS L)
    (h0 : p.1 0 = one w) (h2 : p.1 2 = three w) (hP : p.1 iP = Word.zero w)
    (hI : (p.1 iI).val = j) :
    DetExec M O p.1 p.2 (bodyC L p).1 (bodyC L p).2 (slotTrace (base L p.1 j)) 4 := by
  set i := (p.1 iI).val with hi
  set qq := base L p.1 i
  set r1 := rd p.1 iV0 1 (p.2 qq)
  set r2 := rd r1 iV1 2 (p.2 (qq + 1))
  set r3 := rd r2 iV2 3 (p.2 (qq + 2))
  have h2' : p.1 2 ≠ four w := by rw [h2]; exact three_ne_two L hw h4 hS M hM
  have h2t : p.1 2 ≠ two w := by
    rw [h2]; exact ofNat_ne (lt_pow hw (by norm_num)) (lt_pow hw (by norm_num)) (by norm_num)
  have l1 : ∀ x, Fixed x → r1 x = p.1 x := fun x hx => rd_fixed _ _ _ _ x hx (fixed_ne hx).2.2.1.symm
  have l2 : ∀ x, Fixed x → r2 x = p.1 x := fun x hx =>
    (rd_fixed _ _ _ _ x hx (fixed_ne hx).2.2.2.1.symm).trans (l1 x hx)
  have l3 : ∀ x, Fixed x → r3 x = p.1 x := fun x hx =>
    (rd_fixed _ _ _ _ x hx (fixed_ne hx).2.2.2.2.1.symm).trans (l2 x hx)
  have f0 : Fixed 0 := Or.inl (by decide)
  have f2 : Fixed 2 := Or.inl (by decide)
  have fB0 : Fixed iB0 := Or.inr (Or.inl rfl)
  have fB1 : Fixed iB1 := Or.inr (Or.inr (Or.inl rfl))
  have I1 : (r1 iI).val = i := by simp only [r1]; rw [rd_I p.1 iV0 1 _ (by decide)]
  have I2 : (r2 iI).val = i := by simp only [r2]; rw [rd_I r1 iV1 2 _ (by decide), I1]
  have I3 : (r3 iI).val = i := by simp only [r3]; rw [rd_I r2 iV2 3 _ (by decide), I2]
  have B1 : base L r1 i = qq := by simp only [base, qq, l1 iB0 fB0, l1 iB1 fB1]
  have B2 : base L r2 i = qq := by simp only [base, qq, l2 iB0 fB0, l2 iB1 fB1]
  have B3 : base L r3 i = qq := by simp only [base, qq, l3 iB0 fB0, l3 iB1 fB1]
  have s1 : M.step p.1 = .read qq (rd p.1 iV0 1) := by
    rw [hM _ h0 h2' h2t]; simp only [lstep, h2, if_true]
    rw [if_pos (by rw [hP]; rfl), if_pos (by omega)]
  have s2 : M.step r1 = .read (qq + 1) (rd r1 iV1 2) := by
    rw [hM _ (by rw [l1 0 f0, h0]) (by rw [l1 2 f2]; exact h2') (by rw [l1 2 f2]; exact h2t)]
    simp only [lstep, l1 2 f2, h2, if_true]
    rw [if_neg (by simp [r1, ofNat_val (lt_pow hw (show 1 < 4 by norm_num))]),
      if_pos (by simp [r1, ofNat_val (lt_pow hw (show 1 < 4 by norm_num))]), I1, B1]
  have s3 : M.step r2 = .read (qq + 2) (rd r2 iV2 3) := by
    rw [hM _ (by rw [l2 0 f0, h0]) (by rw [l2 2 f2]; exact h2') (by rw [l2 2 f2]; exact h2t)]
    simp only [lstep, l2 2 f2, h2, if_true]
    rw [if_neg (by simp [r2, ofNat_val (lt_pow hw (show 2 < 4 by norm_num))]),
      if_neg (by simp [r2, ofNat_val (lt_pow hw (show 2 < 4 by norm_num))]),
      if_pos (by simp [r2, ofNat_val (lt_pow hw (show 2 < 4 by norm_num))]), I2, B2]
  have s4 : M.step r3 = .write qq (if mtc r3 then Word.zero w else r3 iV0) (afterC r3) := by
    rw [hM _ (by rw [l3 0 f0, h0]) (by rw [l3 2 f2]; exact h2') (by rw [l3 2 f2]; exact h2t)]
    simp only [lstep, l3 2 f2, h2, if_true]
    rw [if_neg (by simp [r3, ofNat_val (lt_pow hw (show 3 < 4 by norm_num))]),
      if_neg (by simp [r3, ofNat_val (lt_pow hw (show 3 < 4 by norm_num))]),
      if_neg (by simp [r3, ofNat_val (lt_pow hw (show 3 < 4 by norm_num))]), I3, B3]
  have hb : bodyC L p = (afterC r3, Function.update p.2 qq (if mtc r3 then Word.zero w else r3 iV0)) := rfl
  rw [hb, ← hI]
  exact (DetExec.read s1 (DetExec.read s2 (DetExec.read s3 (DetExec.write s4 (DetExec.refl _ _))))).cast
    (by simp [slotTrace, qq]) rfl
theorem scan_exec (O : Oracle w) (r0 : Rg w) (m : Mem w) (h0 : r0 0 = one w)
    (h2 : r0 2 = three w) (hP : r0 iP = Word.zero w) (hI : r0 iI = Word.zero w)
    (hF : r0 iF = Word.zero w) (hD : Disj L r0) :
    DetExec M O r0 m (finL (stC L (r0, m) (nS L)).1) (stC L (r0, m) (nS L)).2
      ((List.range (nS L)).flatMap fun i => slotTrace (q L r0 i)) (nS L * 4 + 1) := by
  have hinv := invC L r0 m hw hS hP hI hF hD
  have hloop := DetExec.iter (M := M) (O := O) (fun j => (stC L (r0, m) j).1)
    (fun j => (stC L (r0, m) j).2) (fun i => slotTrace (q L r0 i)) 4 (nS L) (fun j hj => by
      obtain ⟨hfx, hP', hI', -⟩ := hinv j hj.le
      have hb : base L (stC L (r0, m) j).1 j = q L r0 j := by
        simp only [base, q, hfx iB0 (Or.inr (Or.inl rfl)), hfx iB1 (Or.inr (Or.inr (Or.inl rfl)))]
      have := bodyC_exec L hw h4 hS M hM O (stC L (r0, m) j) j hj
        (by rw [hfx 0 (Or.inl (by decide)), h0]) (by rw [hfx 2 (Or.inl (by decide)), h2]) hP'
        (by rw [hI']; exact ofNat_val (by omega))
      rw [hb] at this; exact this)
  obtain ⟨hfx, hP', hI', -⟩ := hinv (nS L) le_rfl
  set pn := stC L (r0, m) (nS L)
  have hfin : M.step pn.1 = .sample 1 Nat.one_pos (fun _ => finL pn.1) := by
    rw [hM _ (by rw [hfx 0 (Or.inl (by decide)), h0])
      (by rw [hfx 2 (Or.inl (by decide)), h2]; exact three_ne_two L hw h4 hS M hM)
      (by rw [hfx 2 (Or.inl (by decide)), h2]
          exact ofNat_ne (lt_pow hw (by norm_num)) (lt_pow hw (by norm_num)) (by norm_num))]
    simp only [lstep, hfx 2 (Or.inl (by decide)), h2, if_true]
    rw [if_pos (by rw [hP']; rfl), if_neg (by rw [hI', ofNat_val hS]; exact lt_irrefl _)]
  exact (hloop.trans (DetExec.skip hfin (DetExec.refl _ _))).cast (by simp) (by ring)
variable (hjw : L.j ≤ w) (hH : ∀ r : Rg w, r 2 = four w → M.step r = .halt)
include hjw hH
theorem lookup_real_exec (O : Oracle w) (r : Rg w) (m : Mem w) (h0 : r 0 = one w)
    (h2 : r 2 = one w) (hP : r iP = Word.zero w) (hI : r iI = Word.zero w)
    (hF : r iF = Word.zero w) (hL1 : L.T0 + 12 * 2 ^ L.j ≤ L.SCR) (hL2 : L.SCR + 12 ≤ L.S0) :
    let B := TwoChoice.hsh L.j O (r 1)
    let p := stC L (r0Of L r B.1 B.2, m) (nS L)
    ∀ f, nS L * 4 + 3 < f → M.run O f r m = PMF.pure (some (finL p.1, p.2, LT L B)) := by
  intro B p f hf
  have h2' : r 2 ≠ four w := by rw [h2]; exact (four_ne_one h4).symm
  have hthree : r 2 ≠ three w := by rw [h2]; exact (three_ne_one L hw h4 hS M hM).symm
  set r1 := Function.update (Function.update r iB0 (binW L.j B.1)) iP (Word.ofNat w 1)
  have s1 : M.step r = .query (TwoChoice.hp0 (r 1)) (fun x =>
      Function.update (Function.update r iB0 (binW L.j (red w L.j x))) iP (Word.ofNat w 1)) := by
    rw [hM _ h0 h2' (by rw [h2]; exact (two_ne_one hw).symm)]
    simp only [lstep, if_neg hthree]; rw [if_pos (by rw [hP]; rfl), if_pos h2]
  have r1_2 : r1 2 = one w := by simp [r1, iP, iB0, h2]
  have r1_0 : r1 0 = one w := by simp [r1, iP, iB0, h0]
  have r1_1 : r1 1 = r 1 := by simp [r1, iP, iB0]
  have s2 : M.step r1 = .query (TwoChoice.hp1 (r 1)) (fun x =>
      start (Function.update r1 iB1 (binW L.j (red w L.j x)))) := by
    rw [hM _ r1_0 (by rw [r1_2]; exact (four_ne_one h4).symm) (by rw [r1_2]; exact (two_ne_one hw).symm)]
    simp only [lstep, r1_2, if_neg (three_ne_one L hw h4 hS M hM).symm, if_true, r1_1]
    rw [if_neg (by simp [r1, ofNat_val (lt_pow hw (show 1 < 4 by norm_num))])]
  obtain ⟨g0, g1, g2, gP, gI, gF, gQ, gB0, gB1⟩ := r0Of_spec L hjw r B.1 B.2 h0 hI hF
  have hD : Disj L (r0Of L r B.1 B.2) := disj_of L hL1 hL2 _
    (by rw [gB0]; exact B.1.isLt) (by rw [gB1]; exact B.2.isLt)
  have hscan := scan_exec L hw h4 hS M hM O (r0Of L r B.1 B.2) m g0 g2 gP gI gF hD
  have hq : ∀ i, q L (r0Of L r B.1 B.2) i = slotBase L B.1.val B.2.val i := by
    intro i; simp only [q, base, gB0, gB1]
  have hex := DetExec.query s1 (DetExec.query s2 hscan)
  have hhalt : M.step (finL p.1) = .halt := hH _ (by simp [finL, iP, iI, iF])
  have := hex.run_eq hhalt f (by omega)
  rw [this]; simp only [LT, hq]; rfl
theorem lookup_none_run (O : Oracle w) (r : Rg w) (m : Mem w) (h0 : r 0 = one w)
    (h2 : r 2 = Word.zero w) (hP : r iP = Word.zero w) (hI : r iI = Word.zero w)
    (hF : r iF = Word.zero w) (hL1 : L.T0 + 12 * 2 ^ L.j ≤ L.SCR) (hL2 : L.SCR + 12 ≤ L.S0) :
    ∀ f, nS L * 4 + 3 < f → M.run O f r m =
      (PMF.uniformOfFintype (Fin (2 ^ L.j) × Fin (2 ^ L.j))).map (fun B =>
        let p := stC L (r0Of L r B.1 B.2, m) (nS L)
        some (finL p.1, p.2, LT L B)) := by
  intro f hf
  obtain ⟨g, rfl⟩ : ∃ g, f = g + 2 := ⟨f - 2, by omega⟩
  have h2' : r 2 ≠ four w := by rw [h2]; exact (four_ne_zero h4).symm
  have hthree : r 2 ≠ three w := by
    rw [h2]; exact fun h => (ofNat_ne (lt_pow hw (by norm_num)) (lt_pow hw (by norm_num))
      (by norm_num : (3 : ℕ) ≠ 0)) (h.symm.trans zero_eq_ofNat)
  have hone : r 2 ≠ one w := by rw [h2]; exact (one_ne_zero' hw).symm
  have s1 : M.step r = .sample (2 ^ L.j) (Nat.two_pow_pos _) (fun b =>
      Function.update (Function.update r iB0 (binW L.j b)) iP (Word.ofNat w 1)) := by
    rw [hM _ h0 h2' (by rw [h2]; exact (ScanHT2.two_ne_zero' hw).symm)]
    simp only [lstep, if_neg hthree]; rw [if_pos (by rw [hP]; rfl), if_neg hone]
  rw [show g + 2 = (g + 1) + 1 from rfl, Machine.run_succ_sample M O _ r m s1, uniform_prod,
    PMF.map_bind]
  refine congrArg (PMF.bind _) (funext fun b0 => ?_)
  set r1 := Function.update (Function.update r iB0 (binW L.j b0)) iP (Word.ofNat w 1)
  have r1_2 : r1 2 = Word.zero w := by simp [r1, iP, iB0, h2]
  have r1_0 : r1 0 = one w := by simp [r1, iP, iB0, h0]
  have s2 : M.step r1 = .sample (2 ^ L.j) (Nat.two_pow_pos _) (fun b =>
      start (Function.update r1 iB1 (binW L.j b))) := by
    rw [hM _ r1_0 (by rw [r1_2]; exact (four_ne_zero h4).symm)
      (by rw [r1_2]; exact (ScanHT2.two_ne_zero' hw).symm)]
    have hz3 : Word.zero w ≠ three w := fun h => hthree (h2.trans h)
    have hz1 : Word.zero w ≠ one w := fun h => hone (h2.trans h)
    simp only [lstep, r1_2]
    rw [if_neg hz3, if_neg (by simp [r1, ofNat_val (lt_pow hw (show 1 < 4 by norm_num))]),
      if_neg hz1]
  rw [Machine.run_succ_sample M O _ r1 m s2, PMF.map_comp, ← PMF.bind_pure_comp]
  refine congrArg (PMF.bind _) (funext fun b1 => ?_)
  obtain ⟨g0, -, g2, gP, gI, gF, -, gB0, gB1⟩ := r0Of_spec L hjw r b0 b1 h0 hI hF
  have hD : Disj L (r0Of L r b0 b1) := disj_of L hL1 hL2 _
    (by rw [gB0]; exact b0.isLt) (by rw [gB1]; exact b1.isLt)
  have hscan := scan_exec L hw h4 hS M hM O (r0Of L r b0 b1) m g0 g2 gP gI gF hD
  have hq : ∀ i, q L (r0Of L r b0 b1) i = slotBase L b0.val b1.val i := by
    intro i; simp only [q, base, gB0, gB1]
  set p := stC L (r0Of L r b0 b1, m) (nS L)
  have hhalt : M.step (finL p.1) = .halt := hH _ (by simp [finL, iP, iI, iF])
  have := hscan.run_eq hhalt g (by omega)
  change M.run O g (r0Of L r b0 b1) m = _ at this
  simp only [Function.comp_apply]
  rw [show start (Function.update r1 iB1 (binW L.j b1)) = r0Of L r b0 b1 from rfl, this]
  simp only [LT, hq]; rfl
end exec
end OblivRAMLib2.CLook4
end
section
set_option autoImplicit false
namespace SmallX.BM
open OblivRAM OblivRAMLib PerfORAM SmallX.EmbedR960 OblivRAMLib2
variable {w : ℕ}
def wd (w a : ℕ) : Word w := Word.ofNat w a
def lp : Fin (960 + 3) := 515
def ls : Fin (960 + 3) := 516
def rA : Fin (960 + 3) := 517
def rB : Fin (960 + 3) := 518
def rC : Fin (960 + 3) := 519
def rD : Fin (960 + 3) := 520
def rE : Fin (960 + 3) := 521
def rF : Fin (960 + 3) := 522
def x0 : Fin (960 + 3) := 523
def x1 : Fin (960 + 3) := 524
def x2 : Fin (960 + 3) := 525
def rG : Fin (960 + 3) := 526
def lclr (r : Rg w) : Rg w := fun i => if 516 ≤ i.val ∧ i.val ≤ 525 then Word.zero w else r i
structure BP (w : ℕ) where
  K : ℕ
  j : ℕ
  z : ℕ
  β : ℕ
  Zb : ℕ
  Hb : ℕ
  T0 : ℕ
  S0 : ℕ
  SB : ℕ
  c1 : Circ w
  c2 : Circ w
  c3 : Circ w
def wrapC (c : Circ w) (A : Rg w → Rg w) (r : Rg w) : Op w 960 :=
  match embedStep c r with
  | .halt => .sample 1 Nat.one_pos (fun _ => A r)
  | op => op
def toPh (ph : ℕ) (r : Rg w) : Rg w := setIdx (Function.update r 0 (wd w ph)) 0
def finR : Rg w := fun i => if i = 2 then CLook4.four w else Word.zero w
def hEnt (z : ℕ) (fl : Bool) (b0 b1 p : ℕ) : ℕ :=
  Pack.pk (z * 8) 2 (fun t => Pack.pk z 6
    (PPeel.mk6 0 (if fl then (if t = 0 then b0 else b1) else 0) (if fl then 1 else 0) 0 0 p))
def nxt (r : Rg w) (q : ℕ) : Rg w := Function.update (lclr r) lp (wd w q)
def hstep (P : BP w) (r : Rg w) : Op w 960 :=
  if (r ls).val = 0 then
    if (r lp).val < 2 ^ P.K then
      .read (P.Zb + 3 * (r lp).val) (fun v => Function.update (Function.update r rA v) ls (wd w 1))
    else .sample 1 Nat.one_pos (fun _ => toPh 4 (Function.update r lp (Word.zero w)))
  else if (r ls).val = 1 then
    .read (P.Zb + 3 * (r lp).val + 1) (fun v => Function.update (Function.update r rB v) ls (wd w 2))
  else if (r ls).val = 2 then
    .query (TwoChoice.hp0 (r rB)) (fun x =>
      Function.update (Function.update r rC (wd w (red w P.j x).val)) ls (wd w 3))
  else if (r ls).val = 3 then
    .query (TwoChoice.hp1 (r rB)) (fun x =>
      Function.update (Function.update r rD (wd w (red w P.j x).val)) ls (wd w 4))
  else if (r ls).val = 4 then
    .read (P.Hb + (r lp).val / 2 ^ (P.β - 1)) (fun v => Function.update (Function.update r rE v) ls (wd w 5))
  else
    .write (P.Hb + (r lp).val / 2 ^ (P.β - 1))
      (wd w ((r rE).val + hEnt P.z (decide (r rA = wd w 1)) (r rC).val (r rD).val (r lp).val *
        2 ^ (2 * (P.z * 8) * ((r lp).val % 2 ^ (P.β - 1)))))
      (nxt r ((r lp).val + 1))
def phy (P : BP w) (d : ℕ) : ℕ := if d < P.S0 then P.T0 + 4 * d else P.SB + 3 * (d - P.S0)
def slotOf (P : BP w) (v : Word w) (e : ℕ) : ℕ :=
  Pack.ent P.z (Pack.ent (P.z * 8) v.val e) 3
def rstep (P : BP w) (r : Rg w) : Op w 960 :=
  if (r ls).val = 0 then
    if (r lp).val < 2 ^ P.K then
      .read (P.Hb + (r lp).val / 2 ^ P.β) (fun v =>
        Function.update (Function.update r rF (wd w (slotOf P v ((r lp).val % 2 ^ P.β)))) ls (wd w 1))
    else .sample 1 Nat.one_pos (fun _ => toPh 6 (Function.update (Function.update r lp (Word.zero w)) rG
      (Word.zero w)))
  else if (r ls).val = 1 then
    .read (P.Zb + 3 * (r lp).val) (fun v => Function.update (Function.update r x0 v) ls (wd w 2))
  else if (r ls).val = 2 then
    .read (P.Zb + 3 * (r lp).val + 1) (fun v => Function.update (Function.update r x1 v) ls (wd w 3))
  else if (r ls).val = 3 then
    .read (P.Zb + 3 * (r lp).val + 2) (fun v => Function.update (Function.update r x2 v) ls (wd w 4))
  else if (r ls).val = 4 then
    .write (phy P (r rF).val) (r x0) (Function.update r ls (wd w 5))
  else if (r ls).val = 5 then
    .write (phy P (r rF).val + 1) (r x1) (Function.update r ls (wd w 6))
  else if (r ls).val = 6 then
    .write (phy P (r rF).val + 2) (r x2) (Function.update r ls (wd w 7))
  else
    if (r rF).val < P.S0 then
      .write (P.T0 + 4 * (r rF).val + 3) (r rG)
        (Function.update (nxt r ((r lp).val + 1)) rG
          (wd w ((r rG).val + if r x0 = wd w 1 then 1 else 0)))
    else .sample 1 Nat.one_pos (fun _ => Function.update (nxt r ((r lp).val + 1)) rG
          (wd w ((r rG).val + if r x0 = wd w 1 then 1 else 0)))
def MB (P : BP w) (ex : Rg w → Op w 960) : Machine w 960 where
  step r := if r 2 = CLook4.four w then .halt
    else if r 0 = Word.zero w then wrapC P.c1 (toPh 3) r
    else if r 0 = wd w 3 then hstep P r
    else if r 0 = wd w 4 then wrapC P.c2 (toPh 5) r
    else if r 0 = wd w 5 then rstep P r
    else if r 0 = wd w 6 then wrapC P.c3 (fun _ => finR) r
    else ex r
section sel
variable (P : BP w) (ex : Rg w → Op w 960) (hw : 3 ≤ w)
include hw
theorem p8 {a : ℕ} (ha : a < 8) : a < 2 ^ w :=
  lt_of_lt_of_le ha (by calc 8 = 2 ^ 3 := by norm_num
    _ ≤ 2 ^ w := Nat.pow_le_pow_right (by norm_num) hw)
theorem wd_ne {a b : ℕ} (ha : a < 8) (hb : b < 8) (h : a ≠ b) : wd w a ≠ wd w b :=
  ScanHT.ofNat_ne (p8 hw ha) (p8 hw hb) h
omit hw in
theorem wd_zero : wd w 0 = Word.zero w := by
  unfold wd Word.ofNat Word.zero; simp
theorem zero_ne_wd {a : ℕ} (ha : 0 < a) (ha8 : a < 8) : Word.zero w ≠ wd w a := by
  rw [← wd_zero]; exact wd_ne hw (by norm_num) ha8 (by omega)
omit hw in
theorem sel_H (r : Rg w) (h2 : r 2 = CLook4.four w) : (MB P ex).step r = .halt := by
  simp only [MB, h2, if_true]
omit hw in
theorem sel_c1 (r : Rg w) (h0 : r 0 = Word.zero w) (h2 : r 2 ≠ CLook4.four w) :
    (MB P ex).step r = wrapC P.c1 (toPh 3) r := by
  simp only [MB, if_neg h2, h0, if_true]
theorem sel_h (r : Rg w) (h0 : r 0 = wd w 3) (h2 : r 2 ≠ CLook4.four w) :
    (MB P ex).step r = hstep P r := by
  simp only [MB, if_neg h2, h0, if_neg ((zero_ne_wd hw (a := 3) (by norm_num) (by norm_num)).symm), if_true]
theorem sel_c2 (r : Rg w) (h0 : r 0 = wd w 4) (h2 : r 2 ≠ CLook4.four w) :
    (MB P ex).step r = wrapC P.c2 (toPh 5) r := by
  simp only [MB, if_neg h2, h0, if_neg ((zero_ne_wd hw (a := 4) (by norm_num) (by norm_num)).symm),
    if_neg (wd_ne hw (a := 4) (b := 3) (by norm_num) (by norm_num) (by norm_num)), if_true]
theorem sel_r (r : Rg w) (h0 : r 0 = wd w 5) (h2 : r 2 ≠ CLook4.four w) :
    (MB P ex).step r = rstep P r := by
  simp only [MB, if_neg h2, h0, if_neg ((zero_ne_wd hw (a := 5) (by norm_num) (by norm_num)).symm),
    if_neg (wd_ne hw (a := 5) (b := 3) (by norm_num) (by norm_num) (by norm_num)),
    if_neg (wd_ne hw (a := 5) (b := 4) (by norm_num) (by norm_num) (by norm_num)), if_true]
theorem sel_c3 (r : Rg w) (h0 : r 0 = wd w 6) (h2 : r 2 ≠ CLook4.four w) :
    (MB P ex).step r = wrapC P.c3 (fun _ => finR) r := by
  simp only [MB, if_neg h2, h0, if_neg ((zero_ne_wd hw (a := 6) (by norm_num) (by norm_num)).symm),
    if_neg (wd_ne hw (a := 6) (b := 3) (by norm_num) (by norm_num) (by norm_num)),
    if_neg (wd_ne hw (a := 6) (b := 4) (by norm_num) (by norm_num) (by norm_num)),
    if_neg (wd_ne hw (a := 6) (b := 5) (by norm_num) (by norm_num) (by norm_num)), if_true]
omit hw in
theorem sel_ex (r : Rg w) (h2 : r 2 ≠ CLook4.four w) (h0 : r 0 ≠ Word.zero w) (h3 : r 0 ≠ wd w 3)
    (h4 : r 0 ≠ wd w 4) (h5 : r 0 ≠ wd w 5) (h6 : r 0 ≠ wd w 6) : (MB P ex).step r = ex r := by
  simp only [MB, if_neg h2, if_neg h0, if_neg h3, if_neg h4, if_neg h5, if_neg h6]
end sel
theorem embedStep_ne_halt (c : Circ w) (r : Rg w) (h : gateAt c (idx r) ≠ none) :
    embedStep c r ≠ .halt := by
  unfold embedStep
  rcases hg : gateAt c (idx r) with _ | g
  · exact absurd hg h
  · simp only
    split_ifs <;> simp
theorem wrapC_eq (c : Circ w) (A : Rg w → Rg w) (r : Rg w) (h : gateAt c (idx r) ≠ none) :
    wrapC c A r = embedStep c r := by
  unfold wrapC
  have := embedStep_ne_halt c r h
  revert this
  cases embedStep c r <;> simp
theorem wrapC_end (c : Circ w) (A : Rg w → Rg w) (r : Rg w) (h : gateAt c (idx r) = none) :
    wrapC c A r = .sample 1 Nat.one_pos (fun _ => A r) := by
  unfold wrapC embedStep; rw [h]
theorem gateAt_len (c : Circ w) : gateAt c c.length = none := by
  simp [gateAt]
theorem kept0 : KeptR (0 : Fin (960 + 3)) := by
  refine ⟨?_, by decide, by decide⟩
  unfold Scratch; decide
theorem kept2 : KeptR (2 : Fin (960 + 3)) := by
  refine ⟨?_, by decide, by decide⟩
  unfold Scratch; decide
theorem phaseC_run (M : Machine w 960) (O : Oracle w) (c : Circ w) (A : Rg w → Rg w) (ph : Word w)
    (hsel : ∀ r : Rg w, r 0 = ph → r 2 ≠ CLook4.four w → M.step r = wrapC c A r)
    (hlen : c.length < 2 ^ w * 2 ^ w) (hk : OblivCircuit.Circuit.MaxArity c 512)
    (hm : OblivCircuit.Circuit.MaxSample c (2 ^ w)) (h2k : ∀ g ∈ c, 2 * g.k + 2 < 2 ^ w)
    (r : Rg w) (mem : Mem w) (h0 : r 0 = ph) (h2 : r 2 ≠ CLook4.four w) (hC : Clean r)
    (hI : idx r = 0) (f : ℕ) :
    M.run O (2 * OblivCircuit.Circuit.cost c + 2 * c.length + (f + 1)) r mem =
      (RunD c mem).bind (fun m' =>
        (M.run O f (A (setIdx r c.length)) m').map (prependOut (circTrace c))) := by
  set Q : Rg w → Prop := fun r => r 0 = ph ∧ r 2 ≠ CLook4.four w with hQdef
  have hQ : ∀ r r' : Rg w, (∀ i, KeptR i → r' i = r i) → Q r → Q r' := by
    intro r r' hk' hq
    exact ⟨by rw [hk' 0 kept0]; exact hq.1, by rw [hk' 2 kept2]; exact hq.2⟩
  have hM : ∀ r, Q r → gateAt c (idx r) ≠ none → M.step r = embedStep c r := by
    intro r hq hg
    rw [hsel r hq.1 hq.2, wrapC_eq c A r hg]
  have := circuit_run c M O Q hQ hM hlen hk hm h2k c.length 0 r mem c (by omega) rfl ⟨h0, h2⟩ hC
    hI (f + 1)
  rw [this]
  unfold RunD
  rw [PMF.bind_map]
  congr 1; funext t
  simp only [Function.comp_apply]
  have hQe : Q (setIdx r c.length) :=
    hQ r _ (fun i hi => setIdx_kept _ _ _ hi.2.1 hi.2.2) ⟨h0, h2⟩
  have hg : gateAt c (idx (setIdx r c.length)) = none := by
    rw [idx_setIdx _ _ hlen]; exact gateAt_len c
  rw [Machine.run_succ_skip M O f _ _ (by rw [hsel _ hQe.1 hQe.2, wrapC_end c A _ hg])]
end SmallX.BM
end
section
set_option autoImplicit false
namespace SmallX.BM
open OblivRAM OblivRAMLib PerfORAM SmallX.EmbedR960 OblivRAMLib2 SmallX.Pack SmallX.PORP
variable {w : ℕ}
theorem pk_zero (b : ℕ) : ∀ B, pk b B (fun _ => 0) = 0
  | 0 => rfl
  | B + 1 => by simp [pk, pk_zero b B]
theorem pk_add (b : ℕ) : ∀ (B : ℕ) (f g : ℕ → ℕ) (r0 : ℕ), r0 < B → (∀ r, r ≠ r0 → f r = g r) →
    f r0 = 0 → pk b B g = pk b B f + (g r0 % 2 ^ b) * 2 ^ (b * r0)
  | 0, _, _, _, h, _, _ => absurd h (Nat.not_lt_zero _)
  | B + 1, f, g, r0, hr, hfg, h0 => by
    simp only [pk]
    by_cases h : r0 = B
    · subst h
      rw [pk_congr b r0 f g (fun r hr' => hfg r (by omega)), h0]; simp
    · rw [pk_add b B f g r0 (by omega) hfg h0, hfg B (Ne.symm h)]; ring
theorem wrF_zero (b B base N : ℕ) (mem : ℕ → Word w)
    (hz : ∀ x, base ≤ x → (x - base) * B < N → mem x = Word.zero w) :
    wrF b B base N (fun _ => 0) mem = mem := by
  funext x
  unfold wrF
  split_ifs with h
  · rw [hz x h.1 h.2]
    have : pk b B (fun r => if h : r < B ∧ (x - base) * B + r < N then (fun _ : Fin N => 0) ⟨_, h.2⟩
        else 0) = 0 := by
      rw [pk_congr b B _ (fun _ => 0) (fun r _ => by split_ifs <;> rfl)]; exact pk_zero b B
    simp only [this, Nat.zero_mod]; rfl
  · rfl
theorem div_of_lt {B u r : ℕ} (hB : 0 < B) (hr : r < B) : (u * B + r) / B = u := by
  rw [Nat.add_comm, Nat.add_mul_div_right _ _ hB, Nat.div_eq_of_lt hr, zero_add]
def entsOf (B N : ℕ) (v : Fin N → ℕ) (u : ℕ) : ℕ → ℕ :=
  fun r => if h : r < B ∧ u * B + r < N then v ⟨_, h.2⟩ else 0
theorem wrF_at (b B base N : ℕ) (v : Fin N → ℕ) (mem : ℕ → Word w) (u : ℕ) (hu : u * B < N) :
    wrF b B base N v mem (base + u) =
      ⟨pk b B (entsOf B N v u) % 2 ^ w, Nat.mod_lt _ (Nat.two_pow_pos w)⟩ := by
  unfold wrF entsOf
  rw [if_pos ⟨by omega, by simpa using hu⟩]
  simp only [Nat.add_sub_cancel_left]
theorem wrF_insert (b B base N : ℕ) (hB : 0 < B) (hbw : b * B ≤ w) (v v' : Fin N → ℕ)
    (mem : ℕ → Word w) (p : Fin N) (hv : v p = 0) (hvv : ∀ e, e ≠ p → v e = v' e)
    (hp : v' p < 2 ^ b) :
    Function.update (wrF b B base N v mem) (base + p.val / B)
      (Word.ofNat w ((wrF b B base N v mem (base + p.val / B)).val +
        v' p * 2 ^ (b * (p.val % B)))) = wrF b B base N v' mem := by
  have hpd : p.val / B * B + p.val % B = p.val := Nat.div_add_mod' p.val B
  have hle : p.val / B * B ≤ p.val := Nat.div_mul_le_self _ _
  have hu : p.val / B * B < N := lt_of_le_of_lt hle p.2
  have hc : p.val % B < B ∧ p.val / B * B + p.val % B < N := ⟨Nat.mod_lt _ hB, by rw [hpd]; exact p.2⟩
  have hpe : (⟨p.val / B * B + p.val % B, hc.2⟩ : Fin N) = p := Fin.ext hpd
  funext x
  by_cases hx : x = base + p.val / B
  · subst hx
    rw [Function.update_self, wrF_at b B base N v mem _ hu, wrF_at b B base N v' mem _ hu]
    have key : pk b B (entsOf B N v' (p.val / B)) =
        pk b B (entsOf B N v (p.val / B)) + v' p * 2 ^ (b * (p.val % B)) := by
      rw [pk_add b B (entsOf B N v (p.val / B)) (entsOf B N v' (p.val / B)) (p.val % B) hc.1]
      · unfold entsOf; rw [dif_pos hc, hpe, Nat.mod_eq_of_lt hp]
      · intro r hr
        unfold entsOf
        split_ifs with h1
        · apply hvv; intro he; apply hr
          have := congrArg Fin.val he; simp only at this
          omega
        · rfl
      · unfold entsOf; rw [dif_pos hc, hpe, hv]
    apply Fin.ext
    simp only [Word.ofNat]
    rw [pk_mod_w b B hbw, ← key]
  · rw [Function.update_of_ne hx]
    by_cases hin : base ≤ x ∧ (x - base) * B < N
    · obtain ⟨u, rfl⟩ : ∃ u, x = base + u := ⟨x - base, by omega⟩
      have hu' : u * B < N := by simpa using hin.2
      rw [wrF_at b B base N v mem u hu', wrF_at b B base N v' mem u hu']
      congr 2
      apply pk_congr
      intro r hr
      unfold entsOf
      split_ifs with h1
      · apply hvv; intro he
        have := congrArg Fin.val he; simp only at this
        apply hx
        have h3 : (u * B + r) / B = u := div_of_lt hB hr
        rw [this] at h3; omega
      · rfl
    · rw [wrF_out _ _ _ _ _ _ _ hin, wrF_out _ _ _ _ _ _ _ hin]
section loop
variable (P : BP w) (ex : Rg w → Op w 960) (O : Oracle w) (r : Rg w) (mem : Mem w)
def fl (p : ℕ) : Bool := decide (mem (P.Zb + 3 * p) = wd w 1)
def hb0 (p : ℕ) : ℕ := (red w P.j (O (TwoChoice.hp0 (mem (P.Zb + 3 * p + 1))))).val
def hb1 (p : ℕ) : ℕ := (red w P.j (O (TwoChoice.hp1 (mem (P.Zb + 3 * p + 1))))).val
def Eh (p : ℕ) : ℕ := hEnt P.z (fl P mem p) (hb0 P O mem p) (hb1 P O mem p) p
def hv (q : ℕ) : Fin (2 ^ P.K) → ℕ := fun p => if p.val < q then Eh P O mem p.val else 0
def hmem (q : ℕ) : Mem w := wrF (2 * (P.z * 8)) (2 ^ (P.β - 1)) P.Hb (2 ^ P.K) (hv P O mem q) mem
def hTr (p : ℕ) : Trace :=
  [(false, P.Zb + 3 * p), (false, P.Zb + 3 * p + 1), (false, P.Hb + p / 2 ^ (P.β - 1)),
    (true, P.Hb + p / 2 ^ (P.β - 1))]
def hashTr (q : ℕ) : Trace := (List.range q).flatMap (hTr P)
theorem Eh_lt (p : ℕ) : Eh P O mem p < 2 ^ (2 * (P.z * 8)) := by
  unfold Eh hEnt
  have := pk_lt (P.z * 8) 2 (fun t => pk P.z 6
    (PPeel.mk6 0 (if fl P mem p then (if t = 0 then hb0 P O mem p else hb1 P O mem p) else 0)
      (if fl P mem p then 1 else 0) 0 0 p))
  rw [show P.z * 8 * 2 = 2 * (P.z * 8) by ring] at this
  exact this
theorem nxt_upd (s : Rg w) (i : Fin (960 + 3)) (hi : 516 ≤ i.val ∧ i.val ≤ 525) (v : Word w) (q : ℕ) :
    nxt (Function.update s i v) q = nxt s q := by
  funext x; unfold nxt lclr
  by_cases hx : x = lp
  · subst hx; simp
  · rw [Function.update_of_ne hx, Function.update_of_ne hx]
    split_ifs with h
    · rfl
    · rw [Function.update_of_ne (fun e => h (by subst e; exact hi))]
theorem nxt_nxt (s : Rg w) (p q : ℕ) : nxt (nxt s p) q = nxt s q := by
  funext x; unfold nxt lclr
  by_cases hx : x = lp
  · subst hx; simp
  · rw [Function.update_of_ne hx, Function.update_of_ne hx, Function.update_of_ne hx]
    split_ifs <;> rfl
theorem nxt_lp (s : Rg w) (q : ℕ) : nxt s q lp = wd w q := by simp [nxt]
theorem nxt_ls (s : Rg w) (q : ℕ) : nxt s q ls = Word.zero w := by
  rw [nxt, Function.update_of_ne (by decide : ls ≠ lp)]; simp [lclr, ls]
theorem nxt_low (s : Rg w) (q : ℕ) (i : Fin (960 + 3)) (hi : i.val < 515) : nxt s q i = s i := by
  unfold nxt lclr
  rw [Function.update_of_ne (fun e => by subst e; simp [lp] at hi), if_neg (by omega)]
theorem wd_val {a : ℕ} (ha : a < 2 ^ w) : (wd w a).val = a := Nat.mod_eq_of_lt ha
variable (hw : 3 ≤ w) (hKw : 2 ^ P.K < 2 ^ w) (hbw : 2 * (P.z * 8) * 2 ^ (P.β - 1) ≤ w)
  (hZH : P.Zb + 3 * 2 ^ P.K ≤ P.Hb) (hjw : P.j ≤ w) (h0 : r 0 = wd w 3) (h2 : r 2 ≠ CLook4.four w)
include hw h0 h2 in
theorem hs_ok (s : Rg w) (hs : ∀ i : Fin (960 + 3), i.val < 515 → s i = r i) :
    (MB P ex).step s = hstep P s :=
  sel_h P ex hw s (by rw [hs 0 (by decide), h0]) (by rw [hs 2 (by decide)]; exact h2)
include hw hKw hbw hZH hjw h0 h2 in
theorem hash_iter (p : ℕ) (hp : p < 2 ^ P.K) :
    DetExec (MB P ex) O (nxt r p) (hmem P O mem p) (nxt r (p + 1)) (hmem P O mem (p + 1))
      (hTr P p) 6 := by
  have hpw : p < 2 ^ w := lt_trans hp hKw
  have hB : 0 < 2 ^ (P.β - 1) := Nat.two_pow_pos _
  have hout : ∀ c, c < 2 → hmem P O mem p (P.Zb + 3 * p + c) = mem (P.Zb + 3 * p + c) := by
    intro c hc
    unfold hmem; apply wrF_out; omega
  have v1 : (wd w 1 : Word w).val = 1 := wd_val (p8 hw (by norm_num))
  have hlow : ∀ (s : Rg w) (i : Fin (960 + 3)) (v : Word w), 516 ≤ i.val →
      ∀ x : Fin (960 + 3), x.val < 515 → Function.update s i v x = s x := by
    intro s i v hi x hx
    rw [Function.update_of_ne (fun e => by subst e; omega)]
  set s0 := nxt r p with hs0
  have l0 : ∀ i : Fin (960 + 3), i.val < 515 → s0 i = r i := fun i hi => nxt_low r p i hi
  have e1 : (MB P ex).step s0 = .read (P.Zb + 3 * p)
      (fun v => Function.update (Function.update s0 rA v) ls (wd w 1)) := by
    rw [hs_ok P ex r hw h0 h2 s0 l0]
    unfold hstep
    have a0 : s0 ls = Word.zero w := nxt_ls r p
    have a1 : s0 lp = wd w p := nxt_lp r p
    rw [a0, a1, wd_val hpw]
    simp [Word.zero, hp]
  refine DetExec.read e1 ?_
  set s1 := Function.update (Function.update s0 rA (hmem P O mem p (P.Zb + 3 * p))) ls (wd w 1)
  have l1 : ∀ i : Fin (960 + 3), i.val < 515 → s1 i = r i := fun i hi => by
    simp only [s1]; rw [hlow _ _ _ (by decide) i hi, hlow _ _ _ (by decide) i hi, l0 i hi]
  have e2 : (MB P ex).step s1 = .read (P.Zb + 3 * p + 1)
      (fun v => Function.update (Function.update s1 rB v) ls (wd w 2)) := by
    rw [hs_ok P ex r hw h0 h2 s1 l1]
    unfold hstep
    have : (s1 ls).val = 1 := by simp only [s1, Function.update_self]; exact v1
    have hlp : (s1 lp).val = p := by
      simp only [s1, Function.update_of_ne (by decide : lp ≠ ls), Function.update_of_ne (by decide : lp ≠ rA),
        hs0]
      rw [nxt_lp, wd_val hpw]
    rw [this, hlp]; simp
  refine DetExec.read e2 ?_
  set s2 := Function.update (Function.update s1 rB (hmem P O mem p (P.Zb + 3 * p + 1))) ls (wd w 2)
  have l2 : ∀ i : Fin (960 + 3), i.val < 515 → s2 i = r i := fun i hi => by
    simp only [s2]; rw [hlow _ _ _ (by decide) i hi, hlow _ _ _ (by decide) i hi, l1 i hi]
  have e3 : (MB P ex).step s2 = .query (TwoChoice.hp0 (s2 rB))
      (fun x => Function.update (Function.update s2 rC (wd w (red w P.j x).val)) ls (wd w 3)) := by
    rw [hs_ok P ex r hw h0 h2 s2 l2]
    unfold hstep
    have : (s2 ls).val = 2 := by simp only [s2, Function.update_self]; exact wd_val (p8 hw (by norm_num))
    rw [this]; simp
  refine DetExec.query e3 ?_
  set s3 := Function.update (Function.update s2 rC (wd w (red w P.j (O (TwoChoice.hp0 (s2 rB)))).val))
    ls (wd w 3)
  have l3 : ∀ i : Fin (960 + 3), i.val < 515 → s3 i = r i := fun i hi => by
    simp only [s3]; rw [hlow _ _ _ (by decide) i hi, hlow _ _ _ (by decide) i hi, l2 i hi]
  have e4 : (MB P ex).step s3 = .query (TwoChoice.hp1 (s3 rB))
      (fun x => Function.update (Function.update s3 rD (wd w (red w P.j x).val)) ls (wd w 4)) := by
    rw [hs_ok P ex r hw h0 h2 s3 l3]
    unfold hstep
    have : (s3 ls).val = 3 := by simp only [s3, Function.update_self]; exact wd_val (p8 hw (by norm_num))
    rw [this]; simp
  refine DetExec.query e4 ?_
  set s4 := Function.update (Function.update s3 rD (wd w (red w P.j (O (TwoChoice.hp1 (s3 rB)))).val))
    ls (wd w 4)
  have l4 : ∀ i : Fin (960 + 3), i.val < 515 → s4 i = r i := fun i hi => by
    simp only [s4]; rw [hlow _ _ _ (by decide) i hi, hlow _ _ _ (by decide) i hi, l3 i hi]
  have hlp4 : (s4 lp).val = p := by
    simp only [s4, s3, s2, s1, Function.update_of_ne (by decide : lp ≠ ls),
      Function.update_of_ne (by decide : lp ≠ rA), Function.update_of_ne (by decide : lp ≠ rB),
      Function.update_of_ne (by decide : lp ≠ rC), Function.update_of_ne (by decide : lp ≠ rD),
      hs0]
    rw [nxt_lp, wd_val hpw]
  have e5 : (MB P ex).step s4 = .read (P.Hb + p / 2 ^ (P.β - 1))
      (fun v => Function.update (Function.update s4 rE v) ls (wd w 5)) := by
    rw [hs_ok P ex r hw h0 h2 s4 l4]
    unfold hstep
    have : (s4 ls).val = 4 := by simp only [s4, Function.update_self]; exact wd_val (p8 hw (by norm_num))
    rw [this, hlp4]; simp
  refine DetExec.read e5 ?_
  set s5 := Function.update (Function.update s4 rE (hmem P O mem p (P.Hb + p / 2 ^ (P.β - 1)))) ls (wd w 5)
  have l5 : ∀ i : Fin (960 + 3), i.val < 515 → s5 i = r i := fun i hi => by
    simp only [s5]; rw [hlow _ _ _ (by decide) i hi, hlow _ _ _ (by decide) i hi, l4 i hi]
  have vA : s5 rA = mem (P.Zb + 3 * p) := by
    simp only [s5, s4, s3, s2, s1, Function.update_of_ne (by decide : rA ≠ ls),
      Function.update_of_ne (by decide : rA ≠ rE), Function.update_of_ne (by decide : rA ≠ rD),
      Function.update_of_ne (by decide : rA ≠ rC), Function.update_of_ne (by decide : rA ≠ rB),
      Function.update_self]
    simpa using hout 0 (by norm_num)
  have vB : s3 rB = mem (P.Zb + 3 * p + 1) ∧ s2 rB = mem (P.Zb + 3 * p + 1) := by
    have : s2 rB = mem (P.Zb + 3 * p + 1) := by
      simp only [s2, Function.update_of_ne (by decide : rB ≠ ls), Function.update_self]
      exact hout 1 (by norm_num)
    refine ⟨?_, this⟩
    simp only [s3, Function.update_of_ne (by decide : rB ≠ ls), Function.update_of_ne (by decide : rB ≠ rC)]
    exact this
  have vA : s5 rA = mem (P.Zb + 3 * p) := by
    simp only [s5, s4, s3, s2, s1, Function.update_of_ne (by decide : rA ≠ ls),
      Function.update_of_ne (by decide : rA ≠ rE), Function.update_of_ne (by decide : rA ≠ rD),
      Function.update_of_ne (by decide : rA ≠ rC), Function.update_of_ne (by decide : rA ≠ rB),
      Function.update_self]
    simpa using hout 0 (by norm_num)
  have vB2 : s2 rB = mem (P.Zb + 3 * p + 1) := by
    simp only [s2, Function.update_of_ne (by decide : rB ≠ ls), Function.update_self]
    exact hout 1 (by norm_num)
  have vB3 : s3 rB = mem (P.Zb + 3 * p + 1) := by
    simp only [s3, Function.update_of_ne (by decide : rB ≠ ls), Function.update_of_ne (by decide : rB ≠ rC)]
    exact vB2
  have hjv : ∀ x : Fin (2 ^ P.j), x.val < 2 ^ w := fun x =>
    lt_of_lt_of_le x.2 (Nat.pow_le_pow_right (by norm_num) hjw)
  have vC : (s5 rC).val = hb0 P O mem p := by
    simp only [s5, s4, s3, Function.update_of_ne (by decide : rC ≠ ls),
      Function.update_of_ne (by decide : rC ≠ rE), Function.update_of_ne (by decide : rC ≠ rD),
      Function.update_self, vB2, hb0]
    exact wd_val (hjv _)
  have vD : (s5 rD).val = hb1 P O mem p := by
    simp only [s5, s4, Function.update_of_ne (by decide : rD ≠ ls),
      Function.update_of_ne (by decide : rD ≠ rE), Function.update_self, vB3, hb1]
    exact wd_val (hjv _)
  have vE : s5 rE = hmem P O mem p (P.Hb + p / 2 ^ (P.β - 1)) := by
    simp only [s5, Function.update_of_ne (by decide : rE ≠ ls), Function.update_self]
  have hlp5 : (s5 lp).val = p := by
    simp only [s5, Function.update_of_ne (by decide : lp ≠ ls), Function.update_of_ne (by decide : lp ≠ rE)]
    exact hlp4
  have hn5 : nxt s5 (p + 1) = nxt r (p + 1) := by
    simp only [s5, s4, s3, s2, s1]
    rw [nxt_upd _ ls (by decide), nxt_upd _ rE (by decide), nxt_upd _ ls (by decide),
      nxt_upd _ rD (by decide), nxt_upd _ ls (by decide), nxt_upd _ rC (by decide),
      nxt_upd _ ls (by decide), nxt_upd _ rB (by decide), nxt_upd _ ls (by decide),
      nxt_upd _ rA (by decide), hs0, nxt_nxt]
  have e6 : (MB P ex).step s5 = .write (P.Hb + p / 2 ^ (P.β - 1))
      (wd w ((hmem P O mem p (P.Hb + p / 2 ^ (P.β - 1))).val + Eh P O mem p *
        2 ^ (2 * (P.z * 8) * (p % 2 ^ (P.β - 1))))) (nxt r (p + 1)) := by
    rw [hs_ok P ex r hw h0 h2 s5 l5]
    unfold hstep
    have : (s5 ls).val = 5 := by simp only [s5, Function.update_self]; exact wd_val (p8 hw (by norm_num))
    rw [this, hlp5, hn5, vE, vC, vD, vA]
    simp only [show (5 : ℕ) ≠ 0 by norm_num, show (5 : ℕ) ≠ 1 by norm_num, show (5 : ℕ) ≠ 2 by norm_num,
      show (5 : ℕ) ≠ 3 by norm_num, show (5 : ℕ) ≠ 4 by norm_num, if_false]
    rfl
  have hm6 : Function.update (hmem P O mem p) (P.Hb + p / 2 ^ (P.β - 1))
      (wd w ((hmem P O mem p (P.Hb + p / 2 ^ (P.β - 1))).val + Eh P O mem p *
        2 ^ (2 * (P.z * 8) * (p % 2 ^ (P.β - 1))))) = hmem P O mem (p + 1) := by
    have := wrF_insert (2 * (P.z * 8)) (2 ^ (P.β - 1)) P.Hb (2 ^ P.K) hB hbw (hv P O mem p)
      (hv P O mem (p + 1)) mem ⟨p, hp⟩ (by simp [hv]) (fun e he => by
        unfold hv
        have : e.val ≠ p := fun h => he (Fin.ext h)
        by_cases h1 : e.val < p
        · rw [if_pos h1, if_pos (by omega)]
        · rw [if_neg h1, if_neg (by omega)]) (by simp only [hv]; rw [if_pos (by omega)]; exact Eh_lt P O mem p)
    have hv1 : Eh P O mem p = hv P O mem (p + 1) ⟨p, hp⟩ := by
      simp only [hv]; rw [if_pos (by omega)]
    unfold hmem
    rw [hv1]; exact this
  have d6 := DetExec.write (O := O) e6 (DetExec.refl (nxt r (p + 1)) (Function.update (hmem P O mem p)
    (P.Hb + p / 2 ^ (P.β - 1)) (wd w ((hmem P O mem p (P.Hb + p / 2 ^ (P.β - 1))).val + Eh P O mem p *
        2 ^ (2 * (P.z * 8) * (p % 2 ^ (P.β - 1)))))))
  rw [hm6] at d6
  exact d6
include hw hKw hbw hZH hjw h0 h2 in
theorem hash_loop (q : ℕ) (hq : q ≤ 2 ^ P.K) :
    DetExec (MB P ex) O (nxt r 0) (hmem P O mem 0) (nxt r q) (hmem P O mem q) (hashTr P q) (q * 6) :=
  DetExec.iter (fun p => nxt r p) (hmem P O mem) (hTr P) 6 q
    (fun p hp => hash_iter P ex O r mem hw hKw hbw hZH hjw h0 h2 p (by omega))
theorem hmem_zero (hz : ∀ x, P.Hb ≤ x → (x - P.Hb) * 2 ^ (P.β - 1) < 2 ^ P.K → mem x = Word.zero w) :
    hmem P O mem 0 = mem := by
  unfold hmem
  have : hv P O mem 0 = fun _ => 0 := by funext p; simp [hv]
  rw [this]; exact wrF_zero _ _ _ _ mem hz
include hw hKw h0 h2 in
theorem hash_exit :
    (MB P ex).step (nxt r (2 ^ P.K)) =
      .sample 1 Nat.one_pos (fun _ => toPh 4 (Function.update (nxt r (2 ^ P.K)) lp (Word.zero w))) := by
  rw [hs_ok P ex r hw h0 h2 _ (fun i hi => nxt_low r _ i hi)]
  unfold hstep
  simp only [nxt_ls, nxt_lp, wd_val hKw]
  simp [Word.zero]
include hw hKw hbw hZH hjw h0 h2 in
theorem hash_full (hz : ∀ x, P.Hb ≤ x → (x - P.Hb) * 2 ^ (P.β - 1) < 2 ^ P.K → mem x = Word.zero w) :
    DetExec (MB P ex) O (nxt r 0) mem (toPh 4 (Function.update (nxt r (2 ^ P.K)) lp (Word.zero w)))
      (hmem P O mem (2 ^ P.K)) (hashTr P (2 ^ P.K)) (2 ^ P.K * 6 + 1) := by
  have h1 := hash_loop P ex O r mem hw hKw hbw hZH hjw h0 h2 (2 ^ P.K) le_rfl
  rw [hmem_zero P O mem hz] at h1
  exact (h1.trans (DetExec.skip (hash_exit P ex r hw hKw h0 h2) (DetExec.refl _ _))).cast (by simp) rfl
end loop
end SmallX.BM
end
section
set_option autoImplicit false
namespace SmallX.BM
open OblivRAM OblivRAMLib PerfORAM SmallX.EmbedR960 OblivRAMLib2 SmallX.Pack SmallX.PORP
variable {w : ℕ}
section route
variable (P : BP w)
def dOf (m : Mem w) (p : ℕ) : ℕ := slotOf P (m (P.Hb + p / 2 ^ P.β)) (p % 2 ^ P.β)
def wrIt (p c : ℕ) (m : Mem w) : Mem w :=
  let d := dOf P m p
  let m3 := Function.update (Function.update (Function.update m (phy P d) (m (P.Zb + 3 * p)))
    (phy P d + 1) (m (P.Zb + 3 * p + 1))) (phy P d + 2) (m (P.Zb + 3 * p + 2))
  if d < P.S0 then Function.update m3 (P.T0 + 4 * d + 3) (wd w c) else m3
def rIt (p : ℕ) (x : Mem w × ℕ) : Mem w × ℕ :=
  (wrIt P p x.2 x.1, x.2 + if x.1 (P.Zb + 3 * p) = wd w 1 then 1 else 0)
def rSt (mem : Mem w) : ℕ → Mem w × ℕ
  | 0 => (mem, 0)
  | p + 1 => rIt P p (rSt mem p)
def rTr (p : ℕ) (m : Mem w) : Trace :=
  [(false, P.Hb + p / 2 ^ P.β), (false, P.Zb + 3 * p), (false, P.Zb + 3 * p + 1),
    (false, P.Zb + 3 * p + 2), (true, phy P (dOf P m p)), (true, phy P (dOf P m p) + 1),
    (true, phy P (dOf P m p) + 2)] ++
    (if dOf P m p < P.S0 then [(true, P.T0 + 4 * dOf P m p + 3)] else [])
def routeTr (mem : Mem w) (q : ℕ) : Trace := (List.range q).flatMap (fun p => rTr P p (rSt P mem p).1)
theorem rSt_le (mem : Mem w) : ∀ p, (rSt P mem p).2 ≤ p
  | 0 => le_rfl
  | p + 1 => by
    have := rSt_le mem p
    simp only [rSt, rIt]; split_ifs <;> omega
def rs (r : Rg w) (p c : ℕ) : Rg w := Function.update (nxt r p) rG (wd w c)
variable (ex : Rg w → Op w 960) (O : Oracle w) (r : Rg w) (mem : Mem w)
  (hw : 3 ≤ w) (hKw : 2 ^ P.K < 2 ^ w) (hzw : P.z ≤ w)
  (h0 : r 0 = wd w 5) (h2 : r 2 ≠ CLook4.four w)
include hw h0 h2 in
theorem rs_ok (s : Rg w) (hs : ∀ i : Fin (960 + 3), i.val < 515 → s i = r i) :
    (MB P ex).step s = rstep P s :=
  sel_r P ex hw s (by rw [hs 0 (by decide), h0]) (by rw [hs 2 (by decide)]; exact h2)
theorem low_upd (s : Rg w) (i : Fin (960 + 3)) (v : Word w) (hi : 515 ≤ i.val)
    (x : Fin (960 + 3)) (hx : x.val < 515) : Function.update s i v x = s x := by
  rw [Function.update_of_ne (fun e => by subst e; omega)]
theorem slotOf_lt (v : Word w) (e : ℕ) : slotOf P v e < 2 ^ P.z := ent_lt _ _ _
include hw hKw hzw h0 h2 in
theorem route_iter (p c : ℕ) (hp : p < 2 ^ P.K) (hc : c ≤ p) (m : Mem w) :
    DetExec (MB P ex) O (rs r p c) m (rs r (p + 1) (rIt P p (m, c)).2) (rIt P p (m, c)).1
      (rTr P p m) 8 := by
  have hpw : p < 2 ^ w := lt_trans hp hKw
  have hcw : c + 1 < 2 ^ w := by omega
  have hdw : ∀ v : Word w, ∀ e, slotOf P v e < 2 ^ w := fun v e =>
    lt_of_lt_of_le (slotOf_lt P v e) (Nat.pow_le_pow_right (by norm_num) hzw)
  have wv : ∀ k, k < 8 → (wd w k : Word w).val = k := fun k hk => wd_val (p8 hw hk)
  set s0 := rs r p c with hs0
  have l0 : ∀ i : Fin (960 + 3), i.val < 515 → s0 i = r i := fun i hi => by
    simp only [hs0, rs]; rw [low_upd _ _ _ (by decide) i hi, nxt_low r p i hi]
  have a0 : s0 ls = Word.zero w := by
    simp only [hs0, rs]; rw [Function.update_of_ne (by decide), nxt_ls]
  have a1 : s0 lp = wd w p := by
    simp only [hs0, rs]; rw [Function.update_of_ne (by decide), nxt_lp]
  have a2 : s0 rG = wd w c := by simp only [hs0, rs, Function.update_self]
  set d := dOf P m p with hd
  have e1 : (MB P ex).step s0 = .read (P.Hb + p / 2 ^ P.β) (fun v =>
      Function.update (Function.update s0 rF (wd w (slotOf P v (p % 2 ^ P.β)))) ls (wd w 1)) := by
    rw [rs_ok P ex r hw h0 h2 s0 l0]
    unfold rstep
    rw [a0, a1, wd_val hpw]
    simp [Word.zero, hp]
  refine DetExec.read e1 ?_
  set s1 := Function.update (Function.update s0 rF (wd w (slotOf P (m (P.Hb + p / 2 ^ P.β)) (p % 2 ^ P.β))))
    ls (wd w 1) with hs1
  have l1 : ∀ i : Fin (960 + 3), i.val < 515 → s1 i = r i := fun i hi => by
    simp only [hs1]; rw [low_upd _ _ _ (by decide) i hi, low_upd _ _ _ (by decide) i hi, l0 i hi]
  have b1 : s1 ls = wd w 1 ∧ s1 lp = wd w p ∧ s1 rG = wd w c ∧ (s1 rF).val = d := by
    simp only [hs1, Function.update_self, Function.update_of_ne (by decide : lp ≠ ls),
      Function.update_of_ne (by decide : lp ≠ rF), Function.update_of_ne (by decide : rG ≠ ls),
      Function.update_of_ne (by decide : rG ≠ rF), Function.update_of_ne (by decide : rF ≠ ls), a1, a2,
      true_and]
    exact wd_val (hdw _ _)
  have e2 : (MB P ex).step s1 = .read (P.Zb + 3 * p)
      (fun v => Function.update (Function.update s1 x0 v) ls (wd w 2)) := by
    rw [rs_ok P ex r hw h0 h2 s1 l1]
    unfold rstep
    rw [b1.1, b1.2.1, wv 1 (by norm_num), wd_val hpw]; simp
  refine DetExec.read e2 ?_
  set s2 := Function.update (Function.update s1 x0 (m (P.Zb + 3 * p))) ls (wd w 2) with hs2
  have l2 : ∀ i : Fin (960 + 3), i.val < 515 → s2 i = r i := fun i hi => by
    simp only [hs2]; rw [low_upd _ _ _ (by decide) i hi, low_upd _ _ _ (by decide) i hi, l1 i hi]
  have b2 : s2 ls = wd w 2 ∧ s2 lp = wd w p ∧ s2 rG = wd w c ∧ (s2 rF).val = d ∧
      s2 x0 = m (P.Zb + 3 * p) := by
    simp only [hs2, Function.update_self, Function.update_of_ne (by decide : lp ≠ ls),
      Function.update_of_ne (by decide : lp ≠ x0), Function.update_of_ne (by decide : rG ≠ ls),
      Function.update_of_ne (by decide : rG ≠ x0), Function.update_of_ne (by decide : rF ≠ ls),
      Function.update_of_ne (by decide : rF ≠ x0), Function.update_of_ne (by decide : x0 ≠ ls), b1,
      true_and]
  have e3 : (MB P ex).step s2 = .read (P.Zb + 3 * p + 1)
      (fun v => Function.update (Function.update s2 x1 v) ls (wd w 3)) := by
    rw [rs_ok P ex r hw h0 h2 s2 l2]
    unfold rstep
    rw [b2.1, b2.2.1, wv 2 (by norm_num), wd_val hpw]; simp
  refine DetExec.read e3 ?_
  set s3 := Function.update (Function.update s2 x1 (m (P.Zb + 3 * p + 1))) ls (wd w 3) with hs3
  have l3 : ∀ i : Fin (960 + 3), i.val < 515 → s3 i = r i := fun i hi => by
    simp only [hs3]; rw [low_upd _ _ _ (by decide) i hi, low_upd _ _ _ (by decide) i hi, l2 i hi]
  have b3 : s3 ls = wd w 3 ∧ s3 lp = wd w p ∧ s3 rG = wd w c ∧ (s3 rF).val = d ∧
      s3 x0 = m (P.Zb + 3 * p) ∧ s3 x1 = m (P.Zb + 3 * p + 1) := by
    simp only [hs3, Function.update_self, Function.update_of_ne (by decide : lp ≠ ls),
      Function.update_of_ne (by decide : lp ≠ x1), Function.update_of_ne (by decide : rG ≠ ls),
      Function.update_of_ne (by decide : rG ≠ x1), Function.update_of_ne (by decide : rF ≠ ls),
      Function.update_of_ne (by decide : rF ≠ x1), Function.update_of_ne (by decide : x0 ≠ ls),
      Function.update_of_ne (by decide : x0 ≠ x1), Function.update_of_ne (by decide : x1 ≠ ls), b2,
      true_and]
  have e4 : (MB P ex).step s3 = .read (P.Zb + 3 * p + 2)
      (fun v => Function.update (Function.update s3 x2 v) ls (wd w 4)) := by
    rw [rs_ok P ex r hw h0 h2 s3 l3]
    unfold rstep
    rw [b3.1, b3.2.1, wv 3 (by norm_num), wd_val hpw]; simp
  refine DetExec.read e4 ?_
  set s4 := Function.update (Function.update s3 x2 (m (P.Zb + 3 * p + 2))) ls (wd w 4) with hs4
  have l4 : ∀ i : Fin (960 + 3), i.val < 515 → s4 i = r i := fun i hi => by
    simp only [hs4]; rw [low_upd _ _ _ (by decide) i hi, low_upd _ _ _ (by decide) i hi, l3 i hi]
  have b4 : s4 ls = wd w 4 ∧ s4 lp = wd w p ∧ s4 rG = wd w c ∧ (s4 rF).val = d ∧
      s4 x0 = m (P.Zb + 3 * p) ∧ s4 x1 = m (P.Zb + 3 * p + 1) ∧ s4 x2 = m (P.Zb + 3 * p + 2) := by
    simp only [hs4, Function.update_self, Function.update_of_ne (by decide : lp ≠ ls),
      Function.update_of_ne (by decide : lp ≠ x2), Function.update_of_ne (by decide : rG ≠ ls),
      Function.update_of_ne (by decide : rG ≠ x2), Function.update_of_ne (by decide : rF ≠ ls),
      Function.update_of_ne (by decide : rF ≠ x2), Function.update_of_ne (by decide : x0 ≠ ls),
      Function.update_of_ne (by decide : x0 ≠ x2), Function.update_of_ne (by decide : x1 ≠ ls),
      Function.update_of_ne (by decide : x1 ≠ x2), Function.update_of_ne (by decide : x2 ≠ ls), b3,
      true_and]
  have e5 : (MB P ex).step s4 = .write (phy P d) (m (P.Zb + 3 * p)) (Function.update s4 ls (wd w 5)) := by
    rw [rs_ok P ex r hw h0 h2 s4 l4]
    unfold rstep
    rw [b4.1, wv 4 (by norm_num), b4.2.2.2.1, b4.2.2.2.2.1]; simp
  refine DetExec.write e5 ?_
  set s5 := Function.update s4 ls (wd w 5) with hs5
  have l5 : ∀ i : Fin (960 + 3), i.val < 515 → s5 i = r i := fun i hi => by
    simp only [hs5]; rw [low_upd _ _ _ (by decide) i hi, l4 i hi]
  have b5 : s5 ls = wd w 5 ∧ s5 lp = wd w p ∧ s5 rG = wd w c ∧ (s5 rF).val = d ∧
      s5 x0 = m (P.Zb + 3 * p) ∧ s5 x1 = m (P.Zb + 3 * p + 1) ∧ s5 x2 = m (P.Zb + 3 * p + 2) := by
    simp only [hs5, Function.update_self, Function.update_of_ne (by decide : lp ≠ ls),
      Function.update_of_ne (by decide : rG ≠ ls), Function.update_of_ne (by decide : rF ≠ ls),
      Function.update_of_ne (by decide : x0 ≠ ls), Function.update_of_ne (by decide : x1 ≠ ls),
      Function.update_of_ne (by decide : x2 ≠ ls), b4, true_and]
  have e6 : (MB P ex).step s5 = .write (phy P d + 1) (m (P.Zb + 3 * p + 1))
      (Function.update s5 ls (wd w 6)) := by
    rw [rs_ok P ex r hw h0 h2 s5 l5]
    unfold rstep
    rw [b5.1, wv 5 (by norm_num), b5.2.2.2.1, b5.2.2.2.2.2.1]; simp
  refine DetExec.write e6 ?_
  set s6 := Function.update s5 ls (wd w 6) with hs6
  have l6 : ∀ i : Fin (960 + 3), i.val < 515 → s6 i = r i := fun i hi => by
    simp only [hs6]; rw [low_upd _ _ _ (by decide) i hi, l5 i hi]
  have b6 : s6 ls = wd w 6 ∧ s6 lp = wd w p ∧ s6 rG = wd w c ∧ (s6 rF).val = d ∧
      s6 x0 = m (P.Zb + 3 * p) ∧ s6 x1 = m (P.Zb + 3 * p + 1) ∧ s6 x2 = m (P.Zb + 3 * p + 2) := by
    simp only [hs6, Function.update_self, Function.update_of_ne (by decide : lp ≠ ls),
      Function.update_of_ne (by decide : rG ≠ ls), Function.update_of_ne (by decide : rF ≠ ls),
      Function.update_of_ne (by decide : x0 ≠ ls), Function.update_of_ne (by decide : x1 ≠ ls),
      Function.update_of_ne (by decide : x2 ≠ ls), b5, true_and]
  have e7 : (MB P ex).step s6 = .write (phy P d + 2) (m (P.Zb + 3 * p + 2))
      (Function.update s6 ls (wd w 7)) := by
    rw [rs_ok P ex r hw h0 h2 s6 l6]
    unfold rstep
    rw [b6.1, wv 6 (by norm_num), b6.2.2.2.1, b6.2.2.2.2.2.2]; simp
  refine DetExec.write e7 ?_
  set s7 := Function.update s6 ls (wd w 7) with hs7
  have l7 : ∀ i : Fin (960 + 3), i.val < 515 → s7 i = r i := fun i hi => by
    simp only [hs7]; rw [low_upd _ _ _ (by decide) i hi, l6 i hi]
  have b7 : s7 ls = wd w 7 ∧ s7 lp = wd w p ∧ s7 rG = wd w c ∧ (s7 rF).val = d ∧
      s7 x0 = m (P.Zb + 3 * p) := by
    simp only [hs7, Function.update_self, Function.update_of_ne (by decide : lp ≠ ls),
      Function.update_of_ne (by decide : rG ≠ ls), Function.update_of_ne (by decide : rF ≠ ls),
      Function.update_of_ne (by decide : x0 ≠ ls), b6, true_and]
  have hn7 : Function.update (nxt s7 (p + 1)) rG (wd w (c + if m (P.Zb + 3 * p) = wd w 1 then 1 else 0)) =
      rs r (p + 1) (rIt P p (m, c)).2 := by
    simp only [rs, rIt]
    simp only [hs7, hs6, hs5, hs4, hs3, hs2, hs1]
    rw [nxt_upd _ ls (by decide), nxt_upd _ ls (by decide), nxt_upd _ ls (by decide),
      nxt_upd _ ls (by decide), nxt_upd _ x2 (by decide), nxt_upd _ ls (by decide),
      nxt_upd _ x1 (by decide), nxt_upd _ ls (by decide), nxt_upd _ x0 (by decide),
      nxt_upd _ ls (by decide), nxt_upd _ rF (by decide), hs0]
    funext i
    by_cases hG : i = rG
    · subst hG; simp only [Function.update_self]
    · rw [Function.update_of_ne hG, Function.update_of_ne hG]
      simp only [rs, nxt, lclr]
      by_cases hl : i = lp
      · subst hl; simp
      · rw [Function.update_of_ne hl, Function.update_of_ne hl]
        unfold lclr
        split_ifs with hh1
        · rfl
        · rw [Function.update_of_ne hG, Function.update_of_ne hl, if_neg hh1]
  have hcv : (wd w c : Word w).val = c := wd_val (by omega)
  have hx0 : (if s7 x0 = wd w 1 then 1 else 0) = (if m (P.Zb + 3 * p) = wd w 1 then 1 else 0) := by
    rw [b7.2.2.2.2]
  have hmem7 : Function.update (Function.update (Function.update m (phy P d) (m (P.Zb + 3 * p)))
      (phy P d + 1) (m (P.Zb + 3 * p + 1))) (phy P d + 2) (m (P.Zb + 3 * p + 2)) =
      (let m3 := Function.update (Function.update (Function.update m (phy P d) (m (P.Zb + 3 * p)))
        (phy P d + 1) (m (P.Zb + 3 * p + 1))) (phy P d + 2) (m (P.Zb + 3 * p + 2)); m3) := rfl
  by_cases hdS : d < P.S0
  · have e8 : (MB P ex).step s7 = .write (P.T0 + 4 * d + 3) (wd w c)
        (rs r (p + 1) (rIt P p (m, c)).2) := by
      rw [rs_ok P ex r hw h0 h2 s7 l7]
      unfold rstep
      rw [b7.1, wv 7 (by norm_num), b7.2.2.2.1, b7.2.2.1, b7.2.1, wd_val hpw, hcv, ← hn7, hx0]
      simp [hdS]
    have d8 := DetExec.write (O := O) e8 (DetExec.refl (rs r (p + 1) (rIt P p (m, c)).2)
      (Function.update (Function.update (Function.update (Function.update m (phy P d) (m (P.Zb + 3 * p)))
        (phy P d + 1) (m (P.Zb + 3 * p + 1))) (phy P d + 2) (m (P.Zb + 3 * p + 2))) (P.T0 + 4 * d + 3) (wd w c)))
    have hm : (rIt P p (m, c)).1 = Function.update (Function.update (Function.update (Function.update m
        (phy P d) (m (P.Zb + 3 * p))) (phy P d + 1) (m (P.Zb + 3 * p + 1))) (phy P d + 2)
        (m (P.Zb + 3 * p + 2))) (P.T0 + 4 * d + 3) (wd w c) := by
      simp only [rIt, wrIt, ← hd, if_pos hdS]
    rw [hm]
    convert d8 using 1
    simp [rTr, ← hd, hdS]
  · have e8 : (MB P ex).step s7 = .sample 1 Nat.one_pos (fun _ => rs r (p + 1) (rIt P p (m, c)).2) := by
      rw [rs_ok P ex r hw h0 h2 s7 l7]
      unfold rstep
      rw [b7.1, wv 7 (by norm_num), b7.2.2.2.1, b7.2.2.1, b7.2.1, wd_val hpw, hcv, ← hn7, hx0]
      simp [hdS]
    have d8 := DetExec.skip (O := O) e8 (DetExec.refl (rs r (p + 1) (rIt P p (m, c)).2)
      (Function.update (Function.update (Function.update m (phy P d) (m (P.Zb + 3 * p)))
        (phy P d + 1) (m (P.Zb + 3 * p + 1))) (phy P d + 2) (m (P.Zb + 3 * p + 2))))
    have hm : (rIt P p (m, c)).1 = Function.update (Function.update (Function.update m
        (phy P d) (m (P.Zb + 3 * p))) (phy P d + 1) (m (P.Zb + 3 * p + 1))) (phy P d + 2)
        (m (P.Zb + 3 * p + 2)) := by
      simp only [rIt, wrIt, ← hd, if_neg hdS]
    rw [hm]
    convert d8 using 1
    simp [rTr, ← hd, hdS]
include hw hKw hzw h0 h2 in
theorem route_loop (q : ℕ) (hq : q ≤ 2 ^ P.K) :
    DetExec (MB P ex) O (rs r 0 0) mem (rs r q (rSt P mem q).2) (rSt P mem q).1 (routeTr P mem q) (q * 8) :=
  DetExec.iter (fun p => rs r p (rSt P mem p).2) (fun p => (rSt P mem p).1)
    (fun p => rTr P p (rSt P mem p).1) 8 q
    (fun p hp => route_iter P ex O r hw hKw hzw h0 h2 p _ (by omega) (rSt_le P mem p) _)
include hw hKw h0 h2 in
theorem route_exit (c : ℕ) :
    (MB P ex).step (rs r (2 ^ P.K) c) = .sample 1 Nat.one_pos (fun _ =>
      toPh 6 (Function.update (Function.update (rs r (2 ^ P.K) c) lp (Word.zero w)) rG (Word.zero w))) := by
  rw [rs_ok P ex r hw h0 h2 _ (fun i hi => by
    simp only [rs]; rw [low_upd _ _ _ (by decide) i hi, nxt_low r _ i hi])]
  unfold rstep
  have a0 : rs r (2 ^ P.K) c ls = Word.zero w := by
    simp only [rs]; rw [Function.update_of_ne (by decide), nxt_ls]
  have a1 : rs r (2 ^ P.K) c lp = wd w (2 ^ P.K) := by
    simp only [rs]; rw [Function.update_of_ne (by decide), nxt_lp]
  rw [a0, a1, wd_val hKw]
  simp [Word.zero]
include hw hKw hzw h0 h2 in
theorem route_full :
    DetExec (MB P ex) O (rs r 0 0) mem
      (toPh 6 (Function.update (Function.update (rs r (2 ^ P.K) (rSt P mem (2 ^ P.K)).2) lp (Word.zero w))
        rG (Word.zero w)))
      (rSt P mem (2 ^ P.K)).1 (routeTr P mem (2 ^ P.K)) (2 ^ P.K * 8 + 1) :=
  ((route_loop P ex O r mem hw hKw hzw h0 h2 (2 ^ P.K) le_rfl).trans
    (DetExec.skip (route_exit P ex r hw hKw h0 h2 _) (DetExec.refl _ _))).cast (by simp) rfl
end route
end SmallX.BM
end
section
set_option autoImplicit false
namespace SmallX.BM
open OblivRAM OblivRAMLib PerfORAM SmallX.EmbedR960 OblivRAMLib2 SmallX.Pack SmallX.PORP
variable {w : ℕ}
def zR : Rg w := fun _ => Word.zero w
theorem clean_upd {r : Rg w} (hC : Clean r) (i : Fin (960 + 3)) (v : Word w) (hi : ¬ Scratch i) :
    Clean (Function.update r i v) := fun x hx => by
  rw [Function.update_of_ne (fun e => hi (by subst e; exact hx))]; exact hC x hx
theorem clean_setIdx {r : Rg w} (hC : Clean r) (n : ℕ) : Clean (setIdx r n) := fun x hx => by
  rw [setIdx_kept _ _ _ (scratch_ne_G hx) (scratch_ne_Gh hx)]; exact hC x hx
theorem clean_toPh {r : Rg w} (hC : Clean r) (ph : ℕ) : Clean (toPh ph r) :=
  clean_setIdx (clean_upd hC 0 _ (by unfold Scratch; decide)) 0
theorem nsc {i : Fin (960 + 3)} (h1 : 515 ≤ i.val) (h2 : i.val ≤ 526) : ¬ Scratch i := by
  intro h; rcases h with h | rfl | rfl
  · omega
  · simp [iR] at h2
  · simp [iJ] at h2
theorem clean_lclr {r : Rg w} (hC : Clean r) : Clean (lclr r) := fun x hx => by
  unfold lclr; split_ifs
  · rfl
  · exact hC x hx
theorem clean_nxt {r : Rg w} (hC : Clean r) (q : ℕ) : Clean (nxt r q) :=
  clean_upd (clean_lclr hC) _ _ (nsc (by decide) (by decide))
theorem clean_rs {r : Rg w} (hC : Clean r) (p c : ℕ) : Clean (rs r p c) :=
  clean_upd (clean_nxt hC p) _ _ (nsc (by decide) (by decide))
theorem clean_zR : Clean (zR : Rg w) := fun _ _ => rfl
theorem idx_toPh (r : Rg w) (ph : ℕ) : idx (toPh ph r) = 0 := by
  unfold toPh; rw [idx_setIdx _ _ (Nat.mul_pos (Nat.two_pow_pos w) (Nat.two_pow_pos w))]
theorem toPh_low (r : Rg w) (ph : ℕ) (i : Fin (960 + 3)) (h0 : i ≠ 0) (h1 : i ≠ iG) (h2 : i ≠ iGh) :
    toPh ph r i = r i := by
  unfold toPh; rw [setIdx_kept _ _ _ h1 h2, Function.update_of_ne h0]
theorem toPh_0 (r : Rg w) (ph : ℕ) : toPh ph r 0 = wd w ph := by
  unfold toPh; rw [setIdx_kept _ _ _ (by decide) (by decide), Function.update_self]
def LZ (r : Rg w) : Prop := ∀ i : Fin (960 + 3), 515 ≤ i.val → i.val ≤ 526 → r i = Word.zero w
theorem nxt_self {r : Rg w} (h : LZ r) : nxt r 0 = r := by
  funext i; unfold nxt lclr
  by_cases hi : i = lp
  · subst hi; rw [Function.update_self, h lp (by decide) (by decide)]; exact wd_zero
  · rw [Function.update_of_ne hi]
    split_ifs with h1
    · exact (h i (by omega) (by omega)).symm
    · rfl
theorem rs_self {r : Rg w} (h : LZ r) : rs r 0 0 = r := by
  unfold rs; rw [nxt_self h]
  funext i
  by_cases hi : i = rG
  · subst hi; rw [Function.update_self, h rG (by decide) (by decide)]; exact wd_zero
  · rw [Function.update_of_ne hi]
theorem LZ_toPh {r : Rg w} (h : LZ r) (ph : ℕ) : LZ (toPh ph r) := fun i h1 h2 => by
  rw [toPh_low _ _ _ (fun e => by subst e; simp at h1) (fun e => by subst e; simp [iG] at h2)
    (fun e => by subst e; simp [iGh] at h2)]
  exact h i h1 h2
theorem LZ_setIdx {r : Rg w} (h : LZ r) (n : ℕ) : LZ (setIdx r n) := fun i h1 h2 => by
  rw [setIdx_kept _ _ _ (fun e => by subst e; simp [iG] at h2) (fun e => by subst e; simp [iGh] at h2)]
  exact h i h1 h2
theorem LZ_zR : LZ (zR : Rg w) := fun _ _ _ => rfl
theorem LZ_hexit {r : Rg w} (h : LZ r) (q : ℕ) : LZ (Function.update (nxt r q) lp (Word.zero w)) := by
  intro i h1 h2
  by_cases hi : i = lp
  · subst hi; rw [Function.update_self]
  · rw [Function.update_of_ne hi]; unfold nxt lclr
    rw [Function.update_of_ne hi]
    split_ifs
    · rfl
    · exact h i h1 h2
section states
variable (P : BP w)
def stA : Rg w := toPh 3 (setIdx zR P.c1.length)
def stB : Rg w := toPh 4 (Function.update (nxt (stA P) (2 ^ P.K)) lp (Word.zero w))
def stC : Rg w := toPh 5 (setIdx (stB P) P.c2.length)
def stD (c : ℕ) : Rg w :=
  toPh 6 (Function.update (Function.update (rs (stC P) (2 ^ P.K) c) lp (Word.zero w)) rG (Word.zero w))
theorem stA_0 : stA P 0 = wd w 3 := toPh_0 _ _
theorem stA_2 : stA P 2 = Word.zero w := by
  unfold stA; rw [toPh_low _ _ _ (by decide) (by decide) (by decide), setIdx_kept _ _ _ (by decide) (by decide)]; rfl
theorem stA_LZ : LZ (stA P) := LZ_toPh (LZ_setIdx LZ_zR _) _
theorem stB_0 : stB P 0 = wd w 4 := toPh_0 _ _
theorem stB_2 : stB P 2 = Word.zero w := by
  unfold stB; rw [toPh_low _ _ _ (by decide) (by decide) (by decide), Function.update_of_ne (by decide),
    nxt_low _ _ _ (by decide), stA_2]
theorem stB_C : Clean (stB P) :=
  clean_toPh (clean_upd (clean_nxt (clean_toPh (clean_setIdx clean_zR _) _) _) _ _
    (nsc (by decide) (by decide))) _
theorem stB_LZ : LZ (stB P) := LZ_toPh (LZ_hexit (stA_LZ P) _) _
theorem stC_0 : stC P 0 = wd w 5 := toPh_0 _ _
theorem stC_2 : stC P 2 = Word.zero w := by
  unfold stC; rw [toPh_low _ _ _ (by decide) (by decide) (by decide), setIdx_kept _ _ _ (by decide) (by decide),
    stB_2]
theorem stC_C : Clean (stC P) := clean_toPh (clean_setIdx (stB_C P) _) _
theorem stC_LZ : LZ (stC P) := LZ_toPh (LZ_setIdx (stB_LZ P) _) _
theorem stD_0 (c : ℕ) : stD P c 0 = wd w 6 := toPh_0 _ _
theorem stD_2 (c : ℕ) : stD P c 2 = Word.zero w := by
  unfold stD; rw [toPh_low _ _ _ (by decide) (by decide) (by decide), Function.update_of_ne (by decide),
    Function.update_of_ne (by decide)]
  unfold rs; rw [Function.update_of_ne (by decide), nxt_low _ _ _ (by decide), stC_2]
theorem stD_C (c : ℕ) : Clean (stD P c) :=
  clean_toPh (clean_upd (clean_upd (clean_rs (stC_C P) _ _) _ _ (nsc (by decide) (by decide))) _ _
    (nsc (by decide) (by decide))) _
end states
def bF (P : BP w) (f : ℕ) : ℕ :=
  (2 * OblivCircuit.Circuit.cost P.c1 + 2 * P.c1.length) +
    ((2 ^ P.K * 6 + 1 + ((2 * OblivCircuit.Circuit.cost P.c2 + 2 * P.c2.length) +
      ((2 ^ P.K * 8 + 1 + ((2 * OblivCircuit.Circuit.cost P.c3 + 2 * P.c3.length) + (f + 1 + 1))) + 1))) + 1)
def CircOK (c : Circ w) : Prop :=
  c.length < 2 ^ w * 2 ^ w ∧ OblivCircuit.Circuit.MaxArity c 512 ∧
    OblivCircuit.Circuit.MaxSample c (2 ^ w) ∧ ∀ g ∈ c, 2 * g.k + 2 < 2 ^ w
theorem bind_congr_supp {α β : Type*} (p : PMF α) (f g : α → PMF β)
    (h : ∀ a ∈ p.support, f a = g a) : p.bind f = p.bind g :=
  OblivRAMLib.TwoChoice.bind_congr_support p f g h
theorem build_run (P : BP w) (ex : Rg w → Op w 960) (O : Oracle w) (mem0 : Mem w)
    (hw : 3 ≤ w) (hKw : 2 ^ P.K < 2 ^ w) (hbw : 2 * (P.z * 8) * 2 ^ (P.β - 1) ≤ w)
    (hZH : P.Zb + 3 * 2 ^ P.K ≤ P.Hb) (hjw : P.j ≤ w) (hzw : P.z ≤ w)
    (h1 : CircOK P.c1) (h2 : CircOK P.c2) (h3 : CircOK P.c3)
    (hz : ∀ m1 ∈ (RunD P.c1 mem0).support, ∀ x, P.Hb ≤ x → (x - P.Hb) * 2 ^ (P.β - 1) < 2 ^ P.K →
      m1 x = Word.zero w) (f : ℕ) :
    (MB P ex).run O (bF P f) zR mem0 =
      (RunD P.c1 mem0).bind (fun m1 => (RunD P.c2 (hmem P O m1 (2 ^ P.K))).bind (fun m2 =>
        (RunD P.c3 (rSt P m2 (2 ^ P.K)).1).map (fun m3 => some (finR, m3,
          circTrace P.c1 ++ (hashTr P (2 ^ P.K) ++ (circTrace P.c2 ++ (routeTr P m2 (2 ^ P.K) ++
            circTrace P.c3))))))) := by
  have h4 : 4 < 2 ^ w := lt_of_lt_of_le (by norm_num) (Nat.pow_le_pow_right (by norm_num) hw)
  have hne : Word.zero w ≠ CLook4.four w := (CLook4.four_ne_zero h4).symm
  unfold bF
  rw [phaseC_run (MB P ex) O P.c1 (toPh 3) (Word.zero w) (fun r h0 h2 => sel_c1 P ex r h0 h2)
    h1.1 h1.2.1 h1.2.2.1 h1.2.2.2 zR mem0 rfl hne clean_zR (by unfold idx zR; simp [Word.zero])]
  apply bind_congr_supp
  intro m1 hm1
  have hA := (hash_full P ex O (stA P) m1 hw hKw hbw hZH hjw (stA_0 P) (by rw [stA_2]; exact hne)
    (hz m1 hm1)).run_prefix
  rw [nxt_self (stA_LZ P)] at hA
  rw [show toPh 3 (setIdx zR P.c1.length) = stA P from rfl, hA]
  rw [show toPh 4 (Function.update (nxt (stA P) (2 ^ P.K)) lp (Word.zero w)) = stB P from rfl]
  rw [phaseC_run (MB P ex) O P.c2 (toPh 5) (wd w 4) (fun r h0 h2 => sel_c2 P ex hw r h0 h2)
    h2.1 h2.2.1 h2.2.2.1 h2.2.2.2 (stB P) _ (stB_0 P) (by rw [stB_2]; exact hne) (stB_C P) (idx_toPh _ _)]
  rw [PMF.map_bind, PMF.map_bind]
  apply bind_congr_supp
  intro m2 _
  have hD := (route_full P ex O (stC P) m2 hw hKw hzw (stC_0 P) (by rw [stC_2]; exact hne)).run_prefix
  rw [rs_self (stC_LZ P)] at hD
  rw [show toPh 5 (setIdx (stB P) P.c2.length) = stC P from rfl, hD]
  rw [show toPh 6 (Function.update (Function.update (rs (stC P) (2 ^ P.K) (rSt P m2 (2 ^ P.K)).2) lp
    (Word.zero w)) rG (Word.zero w)) = stD P (rSt P m2 (2 ^ P.K)).2 from rfl]
  rw [phaseC_run (MB P ex) O P.c3 (fun _ => finR) (wd w 6) (fun r h0 h2 => sel_c3 P ex hw r h0 h2)
    h3.1 h3.2.1 h3.2.2.1 h3.2.2.2 (stD P _) _ (stD_0 P _) (by rw [stD_2]; exact hne) (stD_C P _)
    (idx_toPh _ _)]
  have hH : ∀ m3, (MB P ex).run O (f + 1) finR m3 = PMF.pure (some (finR, m3, [])) := fun m3 =>
    Machine.run_succ_halt _ _ _ _ _ (sel_H P ex _ (by simp [finR]))
  simp only [hH, PMF.map_bind, PMF.pure_map, PMF.map_comp]
  rw [← PMF.bind_pure_comp]
  congr 1; funext m3
  simp [prependOut]
end SmallX.BM
end
section
set_option autoImplicit false
namespace SmallX.PEqv
open OblivRAMLib.CkPeel Finset SmallX.PLay
variable {M : ℕ}
theorem deg_perm (b : Fin M → Fin 2 → ℕ) (st : Fin M → ℕ) (σ : Equiv.Perm (Fin M)) (v : ℕ) :
    deg (fun q t => b (σ q) t) (st ∘ σ) v = deg b st v := by
  unfold deg
  refine Finset.card_bij' (fun p _ => (σ p.1, p.2)) (fun p _ => (σ.symm p.1, p.2)) ?_ ?_ ?_ ?_
  · intro p hp; simpa using hp
  · intro p hp; simpa using hp
  · intro p _; simp
  · intro p _; simp
theorem step_perm (b : Fin M → Fin 2 → ℕ) (st : Fin M → ℕ) (σ : Equiv.Perm (Fin M)) :
    step (fun q t => b (σ q) t) (st ∘ σ) = step b st ∘ σ := by
  funext q
  simp only [step, Function.comp_apply, deg_perm]
theorem iter_perm (b : Fin M → Fin 2 → ℕ) (σ : Equiv.Perm (Fin M)) :
    ∀ (R : ℕ) (st : Fin M → ℕ), iter (fun q t => b (σ q) t) R (st ∘ σ) = iter b R st ∘ σ
  | 0, st => rfl
  | R + 1, st => by
    unfold iter
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply']
    have := iter_perm b σ R st
    unfold iter at this
    rw [this, step_perm]
variable {n j : ℕ}
theorem bq_comp (e : Fin M → Option (Bins j)) (σ : Equiv.Perm (Fin M)) :
    bq (e ∘ σ) = fun q t => bq e (σ q) t := by
  funext q t; unfold bq; rfl
theorem st0_comp (e : Fin M → Option (Bins j)) (σ : Equiv.Perm (Fin M)) :
    st0 (e ∘ σ) = st0 e ∘ σ := by
  funext q; unfold st0; rfl
theorem stR_comp (R : ℕ) (e : Fin M → Option (Bins j)) (σ : Equiv.Perm (Fin M)) :
    stR R (e ∘ σ) = stR R e ∘ σ := by
  unfold stR; rw [bq_comp, st0_comp, iter_perm]
noncomputable def sgF (Q : Fin n ↪ Fin M) (γ : Equiv.Perm (Fin n)) (q : Fin M) : Fin M :=
  match Qinv Q q with
  | some i => Q (γ.symm i)
  | none => q
theorem sgF_inv (Q : Fin n ↪ Fin M) (γ : Equiv.Perm (Fin n)) (q : Fin M) :
    sgF Q γ.symm (sgF Q γ q) = q := by
  unfold sgF
  rcases h : Qinv Q q with _ | i
  · simp only [h]
  · simp only [Qinv_Q, Equiv.symm_symm, Equiv.apply_symm_apply]
    exact ((Qinv_eq_some Q q i).1 h)
noncomputable def sg (Q : Fin n ↪ Fin M) (γ : Equiv.Perm (Fin n)) : Equiv.Perm (Fin M) where
  toFun := sgF Q γ
  invFun := sgF Q γ.symm
  left_inv q := sgF_inv Q γ q
  right_inv q := by have := sgF_inv Q γ.symm q; rwa [Equiv.symm_symm] at this
theorem sg_apply (Q : Fin n ↪ Fin M) (γ : Equiv.Perm (Fin n)) (q : Fin M) : sg Q γ q = sgF Q γ q := rfl
theorem seqQ_actE {β : Type} (hv : Fin n → Option β) (Q : Fin n ↪ Fin M) (γ : Equiv.Perm (Fin n)) :
    seqQ hv (actE γ Q) = seqQ hv Q ∘ sg Q γ := by
  funext q
  simp only [seqQ, Function.comp_apply, Qinv_act, sg_apply, sgF]
  rcases h : Qinv Q q with _ | i
  · simp [h]
  · simp [Qinv_Q]
section perm
variable (m₁ R : ℕ) (hv : Fin n → Option (Bins j)) (Q : Fin n ↪ Fin M) (γ : Equiv.Perm (Fin n))
  (hγ : ∀ i, stR R (seqQ hv Q) (Q i) ≠ 1 → γ i = i)
include hγ
theorem sg_fix (q : Fin M) (hq : stR R (seqQ hv Q) q ≠ 1) : sg Q γ q = q := by
  rw [sg_apply]; unfold sgF
  rcases h : Qinv Q q with _ | i
  · rfl
  · have hQ := (Qinv_eq_some Q q i).1 h
    simp only
    have hi : γ i = i := hγ i (by rw [hQ]; exact hq)
    have : γ.symm i = i := by rw [Equiv.symm_apply_eq]; exact hi.symm
    rw [this, hQ]
theorem sg_act (q : Fin M) : stR R (seqQ hv Q) (sg Q γ q) = 1 ↔ stR R (seqQ hv Q) q = 1 := by
  constructor
  · intro h
    by_contra hq
    rw [sg_fix R hv Q γ hγ q hq] at h; exact hq h
  · intro h
    by_contra hq
    rw [sg_apply] at hq; unfold sgF at hq
    rcases hQi : Qinv Q q with _ | i
    · rw [hQi] at hq; exact hq h
    · rw [hQi] at hq; simp only at hq
      have h1 := hγ _ hq
      rw [Equiv.apply_symm_apply] at h1
      rw [← h1, (Qinv_eq_some Q q i).1 hQi] at hq
      exact hq h
theorem held_sg (q : Fin M) (v : ℕ) :
    held (bq (seqQ hv Q ∘ sg Q γ)) (stR R (seqQ hv Q ∘ sg Q γ)) q v ↔
      held (bq (seqQ hv Q)) (stR R (seqQ hv Q)) q v := by
  rw [bq_comp, stR_comp]
  unfold held
  simp only [Function.comp_apply]
  by_cases hq : stR R (seqQ hv Q) q = 1
  · have h2 := (sg_act R hv Q γ hγ q).2 hq
    rw [h2, hq]; simp
  · rw [sg_fix R hv Q γ hγ q hq]
theorem tabG_sg : tabG R (seqQ hv Q ∘ sg Q γ) = tabG R (seqQ hv Q) := by
  funext t
  unfold tabG
  simp only [held_sg R hv Q γ hγ]
theorem act_sg (q : Fin M) : stR R (seqQ hv Q ∘ sg Q γ) q = 1 ↔ stR R (seqQ hv Q) q = 1 := by
  rw [stR_comp, Function.comp_apply]; exact sg_act R hv Q γ hγ q
theorem stsG_sg : stsG (m₁ := m₁) R (seqQ hv Q ∘ sg Q γ) = stsG R (seqQ hv Q) := by
  funext k
  unfold stsG
  simp only [act_sg R hv Q γ hγ]
theorem nAct_sg : nAct (stR R (seqQ hv Q ∘ sg Q γ)) = nAct (stR R (seqQ hv Q)) := by
  unfold nAct
  congr 1
  ext q
  simp only [mem_filter, mem_univ, true_and]
  exact act_sg R hv Q γ hγ q
theorem layB_perm (hm : nAct (stR R (seqQ hv Q)) ≤ m₁) :
    layB m₁ R hv (actE γ Q) = layB m₁ R hv Q ∧
      stpB m₁ R hv (actE γ Q) = fun k => Option.map γ.symm (stpB m₁ R hv Q k) := by
  have hm' : nAct (stR R (seqQ hv Q ∘ sg Q γ)) ≤ m₁ := by rw [nAct_sg R hv Q γ hγ]; exact hm
  constructor
  · funext t
    unfold layB tabQ
    rw [seqQ_actE, if_pos hm', if_pos hm, tabG_sg R hv Q γ hγ]
    rcases h : tabG R (seqQ hv Q) t with _ | q
    · rfl
    · simp only [Option.bind_some]
      rw [Qinv_act]
      rcases hQi : Qinv Q q with _ | i
      · rfl
      · have hQ := (Qinv_eq_some Q q i).1 hQi
        have hp := (pick_spec _ q h).1
        have hne : stR R (seqQ hv Q) q ≠ 1 := by
          unfold held at hp; rcases hp with ⟨h1, _⟩ | ⟨h1, _⟩ <;> omega
        have hi : γ i = i := hγ i (by rw [hQ]; exact hne)
        simp only [Option.map_some, Option.some.injEq]
        rw [Equiv.symm_apply_eq]; exact hi.symm
  · funext k
    unfold stpB stsQ
    rw [seqQ_actE, if_pos hm', if_pos hm, stsG_sg m₁ R hv Q γ hγ]
    rcases stsG R (seqQ hv Q) k with _ | q
    · rfl
    · simp only [Option.bind_some]
      rw [Qinv_act]
end perm
end SmallX.PEqv
end
section
set_option autoImplicit false
namespace SmallX.PKey
variable {n M : ℕ}
def keyE (g : (Fin n ↪ Fin M) → Equiv.Perm (Fin M)) :
    (Fin n ↪ Fin M) × Equiv.Perm (Fin M) ≃ (Fin n ↪ Fin M) × Equiv.Perm (Fin M) where
  toFun x := (x.1.trans x.2.symm.toEmbedding, g (x.1.trans x.2.symm.toEmbedding) * x.2⁻¹)
  invFun y := (y.1.trans (y.2⁻¹ * g y.1).toEmbedding, y.2⁻¹ * g y.1)
  left_inv x := by
    obtain ⟨P, ψ⟩ := x
    have h : (g (P.trans ψ.symm.toEmbedding) * ψ⁻¹)⁻¹ * g (P.trans ψ.symm.toEmbedding) = ψ := by
      rw [mul_inv_rev, inv_inv, mul_assoc, inv_mul_cancel, mul_one]
    simp only [h]
    refine Prod.ext ?_ rfl
    ext i; simp
  right_inv y := by
    obtain ⟨Q, D⟩ := y
    have hQ : (Q.trans (D⁻¹ * g Q).toEmbedding).trans (D⁻¹ * g Q).symm.toEmbedding = Q := by
      ext i
      show ((D⁻¹ * g Q).symm ((D⁻¹ * g Q) (Q i))).val = (Q i).val
      rw [Equiv.symm_apply_apply]
    simp only [hQ]
    refine Prod.ext rfl ?_
    rw [mul_inv_rev, inv_inv, ← mul_assoc, mul_inv_cancel, one_mul]
theorem key_law [Nonempty (Fin n ↪ Fin M)] (g : (Fin n ↪ Fin M) → Equiv.Perm (Fin M)) :
    (PMF.uniformOfFintype ((Fin n ↪ Fin M) × Equiv.Perm (Fin M))).map
      (fun x => (x.1.trans x.2.symm.toEmbedding, g (x.1.trans x.2.symm.toEmbedding) * x.2⁻¹)) =
      PMF.uniformOfFintype ((Fin n ↪ Fin M) × Equiv.Perm (Fin M)) :=
  OblivRAMLib.uniform_map_equiv (keyE g)
end SmallX.PKey
end
section
namespace PerfORAM
open Equiv Finset
def consPerm {n : ℕ} (D : Finset (Fin n)) (f : Fin n → Fin n) : Finset (Perm (Fin n)) :=
  Finset.univ.filter fun σ => ∀ e ∈ D, σ e = f e
theorem exists_perm_extend {n : ℕ} (D : Finset (Fin n)) (f : Fin n → Fin n) (hf : Set.InjOn f D) :
    ∃ σ : Perm (Fin n), ∀ e ∈ D, σ e = f e := by
  classical
  obtain ⟨g, hg⟩ := Finset.exists_equiv_extend_of_card_eq (t := (Finset.univ : Finset (Fin n)))
    (by simp) (Finset.subset_univ _) hf
  exact ⟨g.trans (Equiv.subtypeUnivEquiv (fun _ => Finset.mem_univ _)), fun e he => by
    simp [hg e he]⟩
theorem card_fixing {n : ℕ} (D : Finset (Fin n)) :
    (Finset.univ.filter fun τ : Perm (Fin n) => ∀ e ∈ D, τ e = e).card = (n - D.card).factorial := by
  classical
  have e1 : {τ : Perm (Fin n) // ∀ a, ¬ (a ∉ D) → τ a = a} ≃
      (Finset.univ.filter fun τ : Perm (Fin n) => ∀ e ∈ D, τ e = e) :=
    { toFun := fun τ => ⟨τ.1, by simpa using fun e he => τ.2 e (by simpa using he)⟩
      invFun := fun τ => ⟨τ.1, fun a ha => (Finset.mem_filter.mp τ.2).2 a (by simpa using ha)⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  rw [← Fintype.card_coe, ← Fintype.card_congr e1,
    ← Fintype.card_congr (Equiv.Perm.subtypeEquivSubtypePerm (fun a : Fin n => a ∉ D)),
    Fintype.card_perm]
  congr 1
  rw [Fintype.card_subtype_compl, Fintype.card_fin, Fintype.card_coe]
theorem card_consPerm {n : ℕ} (D : Finset (Fin n)) (f : Fin n → Fin n) (hf : Set.InjOn f D) :
    (consPerm D f).card = (n - D.card).factorial := by
  classical
  obtain ⟨σ0, h0⟩ := exists_perm_extend D f hf
  rw [← card_fixing D]
  refine Finset.card_bij (fun σ _ => σ0.symm * σ) ?_ ?_ ?_
  · intro σ hσ
    simp only [consPerm, Finset.mem_filter, Finset.mem_univ, true_and] at hσ ⊢
    intro e he
    simp [Perm.mul_apply, hσ e he, ← h0 e he]
  · intro a _ b _ h; exact mul_left_cancel h
  · intro τ hτ
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hτ
    refine ⟨σ0 * τ, ?_, by ext x; simp [Perm.mul_apply]⟩
    simp only [consPerm, Finset.mem_filter, Finset.mem_univ, true_and]
    intro e he; simp [Perm.mul_apply, hτ e he, h0 e he]
end PerfORAM
end
section
set_option autoImplicit false
namespace SmallX.PLaw1
open Finset
section resample
variable {Ω Y : Type} [Fintype Ω] [DecidableEq Y] (f : Ω → Y)
def fib (y : Y) : Finset Ω := univ.filter (fun ω => f ω = y)
theorem fib_ne (ω : Ω) : (fib f (f ω)).Nonempty := ⟨ω, by simp [fib]⟩
noncomputable def rs (ω : Ω) : PMF Ω := PMF.uniformOfFinset (fib f (f ω)) (fib_ne f ω)
theorem rs_supp (ω ω' : Ω) (h : ω' ∈ (rs f ω).support) : f ω' = f ω := by
  unfold rs at h
  rw [PMF.mem_support_uniformOfFinset_iff] at h
  simpa [fib] using h
theorem resample_unif [Nonempty Ω] : (PMF.uniformOfFintype Ω).bind (rs f) = PMF.uniformOfFintype Ω := by
  classical
  ext ω'
  rw [PMF.bind_apply, PMF.uniformOfFintype_apply]
  simp only [PMF.uniformOfFintype_apply]
  have key : ∀ ω, (rs f ω) ω' = if f ω = f ω' then ((fib f (f ω')).card : ENNReal)⁻¹ else 0 := by
    intro ω
    unfold rs
    rw [PMF.uniformOfFinset_apply]
    by_cases h : f ω = f ω'
    · rw [if_pos (by simp [fib, h]), if_pos h, h]
    · rw [if_neg (by simp [fib]; exact fun e => h e.symm), if_neg h]
  simp_rw [key]
  rw [tsum_fintype]
  have : ∀ ω, (Fintype.card Ω : ENNReal)⁻¹ * (if f ω = f ω' then ((fib f (f ω')).card : ENNReal)⁻¹ else 0)
      = if ω ∈ fib f (f ω') then (Fintype.card Ω : ENNReal)⁻¹ * ((fib f (f ω')).card : ENNReal)⁻¹ else 0 := by
    intro ω; by_cases h : f ω = f ω' <;> simp [fib, h]
  simp_rw [this]
  rw [Finset.sum_ite_mem, Finset.univ_inter, Finset.sum_const, nsmul_eq_mul]
  have hc : ((fib f (f ω')).card : ENNReal) ≠ 0 := by
    have := (fib_ne f ω').card_pos; exact_mod_cast this.ne'
  have hc' : ((fib f (f ω')).card : ENNReal) ≠ ⊤ := ENNReal.natCast_ne_top _
  rw [mul_comm, mul_assoc, ENNReal.inv_mul_cancel hc hc', mul_one]
end resample
theorem map_unif_of_card {Ω Y : Type} [Fintype Ω] [Nonempty Ω] [Fintype Y] [Nonempty Y]
    [DecidableEq Y] (f : Ω → Y) (c : ℕ) (hc : ∀ y, (univ.filter fun ω => f ω = y).card = c) :
    (PMF.uniformOfFintype Ω).map f = PMF.uniformOfFintype Y := by
  classical
  have hcard : Fintype.card Ω = Fintype.card Y * c := by
    rw [← Finset.card_univ, Finset.card_eq_sum_card_fiberwise (f := f) (t := univ)
      (fun _ _ => mem_univ _)]
    simp [hc]
  have hc0 : c ≠ 0 := by
    intro h; rw [h, mul_zero] at hcard; exact Fintype.card_ne_zero hcard
  ext y
  rw [PMF.map_apply, PMF.uniformOfFintype_apply, tsum_fintype]
  simp only [PMF.uniformOfFintype_apply]
  have : ∀ ω, (if y = f ω then (Fintype.card Ω : ENNReal)⁻¹ else 0) =
      if ω ∈ univ.filter (fun ω => f ω = y) then (Fintype.card Ω : ENNReal)⁻¹ else 0 := by
    intro ω; by_cases h : f ω = y <;> simp [h, eq_comm]
  simp_rw [this]
  rw [Finset.sum_ite_mem, Finset.univ_inter, Finset.sum_const, nsmul_eq_mul, hc, hcard]
  push_cast
  rw [ENNReal.mul_inv (Or.inr (ENNReal.natCast_ne_top _)) (Or.inr (by exact_mod_cast hc0)),
    mul_comm, mul_assoc, ENNReal.inv_mul_cancel (by exact_mod_cast hc0) (ENNReal.natCast_ne_top _),
    mul_one]
def embOf {n N : ℕ} (h : n ≤ N) (ρ : Equiv.Perm (Fin N)) : Fin n ↪ Fin N :=
  (Fin.castLEEmb h).trans ρ.symm.toEmbedding
theorem embOf_apply {n N : ℕ} (h : n ≤ N) (ρ : Equiv.Perm (Fin N)) (i : Fin n) :
    embOf h ρ i = ρ.symm (Fin.castLE h i) := rfl
theorem embOf_unif {n N : ℕ} (h : n ≤ N) [Nonempty (Fin n ↪ Fin N)] :
    (PMF.uniformOfFintype (Equiv.Perm (Fin N))).map (embOf h) =
      PMF.uniformOfFintype (Fin n ↪ Fin N) := by
  classical
  apply map_unif_of_card _ (N - n).factorial
  intro e
  set D : Finset (Fin N) := univ.image (Fin.castLE h)
  have hD : D.card = n := by
    rw [Finset.card_image_of_injective _ (Fin.castLE_injective h)]; simp
  set g : Fin N → Fin N := fun a => if hA : a.val < n then e ⟨a.val, hA⟩ else a
  have hg : Set.InjOn g D := by
    intro a ha b hb he
    simp only [D, coe_image, coe_univ, Set.image_univ, Set.mem_range] at ha hb
    obtain ⟨i, rfl⟩ := ha; obtain ⟨i', rfl⟩ := hb
    simp only [g, Fin.val_castLE, i.2, i'.2, dif_pos] at he
    have := e.injective he
    ext; simp only [Fin.val_castLE]; exact congrArg Fin.val this
  have hcc := PerfORAM.card_consPerm D g hg
  rw [hD] at hcc
  rw [← hcc]
  refine Finset.card_bij (fun ρ _ => ρ.symm) ?_ ?_ ?_
  · intro ρ hρ
    simp only [mem_filter, mem_univ, true_and] at hρ
    simp only [PerfORAM.consPerm, mem_filter, mem_univ, true_and]
    intro a ha
    simp only [D, mem_image, mem_univ, true_and] at ha
    obtain ⟨i, rfl⟩ := ha
    simp only [g, Fin.val_castLE, i.2, dif_pos]
    rw [← hρ]; rfl
  · intro a _ b _ h; exact Equiv.symm_bijective.injective h
  · intro σ hσ
    simp only [PerfORAM.consPerm, mem_filter, mem_univ, true_and] at hσ
    refine ⟨σ.symm, ?_, by simp⟩
    simp only [mem_filter, mem_univ, true_and]
    ext i
    have := hσ (Fin.castLE h i) (by simp [D])
    simp only [g, Fin.val_castLE, i.2, dif_pos] at this
    rw [embOf_apply, Equiv.symm_symm, this]
open SmallX.PLay SmallX.PEqv OblivRAMLib.CkPeel
theorem seqQ_trans {n M : ℕ} {β : Type} (hv : Fin n → Option β) (Q : Fin n ↪ Fin M)
    (σ : Equiv.Perm (Fin M)) : seqQ hv (Q.trans σ.toEmbedding) = seqQ hv Q ∘ σ.symm := by
  funext q
  simp only [seqQ, Function.comp_apply]
  congr 1
  rcases h : Qinv Q (σ.symm q) with _ | i
  · rcases h' : Qinv (Q.trans σ.toEmbedding) q with _ | i'
    · rfl
    · exfalso
      have := (Qinv_eq_some _ _ _).1 h'
      simp only [Function.Embedding.trans_apply, Equiv.coe_toEmbedding] at this
      have h2 := (Qinv_eq_some Q (σ.symm q) i').2 (by rw [← this]; simp)
      rw [h] at h2; cases h2
  · have := (Qinv_eq_some Q _ i).1 h
    exact (Qinv_eq_some _ _ _).2 (by simp [this])
theorem act_indep {n M j : ℕ} (R : ℕ) (hv : Fin n → Option (Bins j)) (Q Q' : Fin n ↪ Fin M)
    (i : Fin n) : stR R (seqQ hv Q') (Q' i) = stR R (seqQ hv Q) (Q i) := by
  classical
  set D : Finset (Fin M) := univ.image Q
  set g : Fin M → Fin M := fun q => match Qinv Q q with | some i => Q' i | none => q
  have hg : Set.InjOn g D := by
    intro a ha b hb he
    simp only [D, coe_image, coe_univ, Set.image_univ, Set.mem_range] at ha hb
    obtain ⟨i, rfl⟩ := ha; obtain ⟨i', rfl⟩ := hb
    simp only [g, Qinv_Q] at he
    rw [Q'.injective he]
  obtain ⟨σ, hσ⟩ := PerfORAM.exists_perm_extend D g hg
  have hQ' : Q' = Q.trans σ.toEmbedding := by
    ext i
    simp only [Function.Embedding.trans_apply, Equiv.coe_toEmbedding]
    rw [hσ (Q i) (by simp [D])]; simp [g, Qinv_Q]
  rw [hQ', seqQ_trans, stR_comp]
  simp
end SmallX.PLaw1
end
section
set_option autoImplicit false
namespace SmallX.PLaw2
open Finset SmallX.PLaw1 SmallX.PLay SmallX.PEqv OblivRAMLib.CkPeel
section rsv
variable {Ω Y : Type} [Fintype Ω] [Nonempty Ω] [DecidableEq Y] (f : Ω → Y)
noncomputable def rsV (y : Y) : PMF Ω := by
  classical
  exact if h : (fib f y).Nonempty then PMF.uniformOfFinset (fib f y) h
    else PMF.pure (Classical.arbitrary Ω)
theorem rsV_eq (ω : Ω) : rsV f (f ω) = rs f ω := by
  unfold rsV rs; rw [dif_pos (fib_ne f ω)]
theorem rsV_supp (y : Y) (h : ∃ ω, f ω = y) (ω' : Ω) (hω' : ω' ∈ (rsV f y).support) : f ω' = y := by
  obtain ⟨ω, rfl⟩ := h
  rw [rsV_eq] at hω'; exact rs_supp f ω ω' hω'
theorem rsV_bind {β : Type} (H : Y → Ω → PMF β) :
    (PMF.uniformOfFintype Ω).bind (fun ω => (rsV f (f ω)).bind (fun ω' => H (f ω) ω')) =
      (PMF.uniformOfFintype Ω).bind (fun ω' => H (f ω') ω') := by
  have h : ∀ ω, (rsV f (f ω)).bind (fun ω' => H (f ω) ω') = (rs f ω).bind (fun ω' => H (f ω') ω') := by
    intro ω
    rw [rsV_eq]
    exact OblivRAMLib.TwoChoice.bind_congr_support _ _ _ (fun ω' hω' => by rw [rs_supp f ω ω' hω'])
  simp_rw [h]
  rw [← PMF.bind_bind, resample_unif]
end rsv
theorem range_of_map_eq {Ω Ω' Y : Type*} [Fintype Ω] [Nonempty Ω] [Fintype Ω'] [Nonempty Ω']
    (f : Ω → Y) (g : Ω' → Y) (h : (PMF.uniformOfFintype Ω).map f = (PMF.uniformOfFintype Ω').map g)
    (ω : Ω) : ∃ ω', g ω' = f ω := by
  have h1 : f ω ∈ ((PMF.uniformOfFintype Ω).map f).support :=
    (PMF.mem_support_map_iff _ _ _).2 ⟨ω, by simp, rfl⟩
  rw [h, PMF.mem_support_map_iff] at h1
  obtain ⟨ω', -, h'⟩ := h1
  exact ⟨ω', h'⟩
section slots
variable {n m : ℕ} (s : Fin m → Option (Fin n))
  (hs : ∀ p q i, s p = some i → s q = some i → p = q)
def PlI (i : Fin n) : Prop := ∃ k, s k = some i
abbrev OcS (k : Fin m) : Prop := (s k).isSome = true
noncomputable instance instFlatX15 : DecidablePred (PlI s) := fun _ => Classical.dec _
include hs
noncomputable def eOA : Subtype (OcS s) ≃ Subtype (PlI s) where
  toFun k := ⟨(s k.1).get k.2, k.1, by simp⟩
  invFun i := ⟨Classical.choose i.2, by
    have := Classical.choose_spec i.2; unfold OcS; rw [this]; rfl⟩
  left_inv k := by
    apply Subtype.ext
    have h1 := Classical.choose_spec (⟨k.1, by simp⟩ : ∃ k', s k' = some ((s k.1).get k.2))
    exact hs _ _ _ h1 (by simp)
  right_inv i := by
    apply Subtype.ext
    simp only
    have := Classical.choose_spec i.2
    simp [this]
noncomputable def slotE : {γ : Equiv.Perm (Fin n) // ∀ i, ¬ PlI s i → γ i = i} ≃
    {π : Equiv.Perm (Fin m) // ∀ k, ¬ OcS s k → π k = k} :=
  (Equiv.Perm.subtypeEquivSubtypePerm (PlI s)).symm.trans
    ((Equiv.permCongr (eOA s hs).symm).trans (Equiv.Perm.subtypeEquivSubtypePerm (OcS s)))
theorem slotE_spec (γ : {γ : Equiv.Perm (Fin n) // ∀ i, ¬ PlI s i → γ i = i}) (k : Fin m) :
    s ((slotE s hs γ).1 k) = Option.map γ.1 (s k) := by
  classical
  have e0 : (slotE s hs γ).1 = Equiv.Perm.ofSubtype
      (Equiv.permCongr (eOA s hs).symm ((Equiv.Perm.subtypeEquivSubtypePerm (PlI s)).symm γ)) := rfl
  rw [e0]
  by_cases hk : OcS s k
  · rw [Equiv.Perm.ofSubtype_apply_of_mem _ hk, Equiv.permCongr_apply, Equiv.symm_symm]
    set j := (Equiv.Perm.subtypeEquivSubtypePerm (PlI s)).symm γ ((eOA s hs) ⟨k, hk⟩) with hj
    have hsj : s ((eOA s hs).symm j).1 = some j.1 := Classical.choose_spec j.2
    rw [hsj]
    have hval : j.1 = γ.1 ((s k).get hk) := rfl
    rw [hval]
    obtain ⟨i, hi⟩ := Option.isSome_iff_exists.1 hk
    simp [hi]
  · rw [Equiv.Perm.ofSubtype_apply_of_not_mem _ hk]
    have : s k = none := by simpa using hk
    rw [this]; rfl
end slots
section act
variable {n M j : ℕ} (R : ℕ) (hv : Fin n → Option (Bins j))
def actI [Nonempty (Fin n ↪ Fin M)] (i : Fin n) : Prop :=
  stR R (seqQ hv (Classical.arbitrary (Fin n ↪ Fin M))) (Classical.arbitrary (Fin n ↪ Fin M) i) = 1
theorem actI_iff [Nonempty (Fin n ↪ Fin M)] (Q : Fin n ↪ Fin M) (i : Fin n) :
    actI (M := M) R hv i ↔ stR R (seqQ hv Q) (Q i) = 1 := by
  unfold actI; rw [act_indep R hv Q]
theorem placed_stpB [Nonempty (Fin n ↪ Fin M)] (m₁ : ℕ) (Q : Fin n ↪ Fin M)
    (hm : nAct (stR R (seqQ hv Q)) ≤ m₁) (i : Fin n) :
    (∃ k, stpB m₁ R hv Q k = some i) ↔ actI (M := M) R hv i := by
  classical
  rw [actI_iff R hv Q]
  unfold stpB stsQ
  rw [if_pos hm]
  simp only [bindQ]
  unfold stsG
  constructor
  · rintro ⟨k, hk⟩
    exact (pick_spec _ _ hk).1
  · intro h
    have hlt := lt_of_lt_of_le (rk_lt (fun q => stR R (seqQ hv Q) q = 1) (Q i) h) hm
    refine ⟨⟨_, hlt⟩, pick_unique _ (Q i) ⟨h, rfl⟩ ?_⟩
    rintro q' ⟨hq1, hq2⟩
    exact rk_inj _ q' (Q i) hq1 h hq2
end act
end SmallX.PLaw2
end
section
set_option autoImplicit false
namespace SmallX.PLaw2
open Finset SmallX.PLaw1 SmallX.PLay SmallX.PEqv SmallX.PKey OblivRAMLib.CkPeel OblivHT OblivRAM
open OblivHT2
variable {w n N m₁ j : ℕ}
noncomputable def Zof (I : Fin n → Elem w) (P : Fin n ↪ Fin N) : Fin N → Elem w :=
  fun p => (Qinv P p).bind I
def eOf (F : Word w → Bins j) (Z : Fin N → Elem w) (ψ : Equiv.Perm (Fin N)) : Fin N → Option (Bins j) :=
  fun q => (Z (ψ q)).map fun kv => F kv.1
def X0 (I : Fin n → Elem w) : Fin N → Elem w := fun p => if h : p.val < n then I ⟨p.val, h⟩ else none
theorem Qinv_trans (P : Fin n ↪ Fin N) (ψ : Equiv.Perm (Fin N)) (q : Fin N) :
    Qinv (P.trans ψ.symm.toEmbedding) q = Qinv P (ψ q) := by
  rcases h : Qinv P (ψ q) with _ | i
  · rcases h' : Qinv (P.trans ψ.symm.toEmbedding) q with _ | i'
    · rfl
    · exfalso
      have := (Qinv_eq_some _ _ _).1 h'
      simp only [Function.Embedding.trans_apply, Equiv.coe_toEmbedding] at this
      have h2 := (Qinv_eq_some P (ψ q) i').2 (by rw [← this]; simp)
      rw [h] at h2; cases h2
  · have := (Qinv_eq_some P _ i).1 h
    exact (Qinv_eq_some _ _ _).2 (by simp [this])
theorem eOf_Zof (F : Word w → Bins j) (I : Fin n → Elem w) (P : Fin n ↪ Fin N) (ψ : Equiv.Perm (Fin N)) :
    eOf F (Zof I P) ψ = seqQ (SmallX.hvec F I) (P.trans ψ.symm.toEmbedding) := by
  funext q
  simp only [eOf, Zof, seqQ, Qinv_trans]
  rcases Qinv P (ψ q) with _ | i
  · rfl
  · simp [SmallX.hvec]
theorem X0_embOf (I : Fin n → Elem w) (h : n ≤ N) (ρ : Equiv.Perm (Fin N)) :
    X0 I ∘ ⇑ρ = Zof I (embOf h ρ) := by
  funext p
  simp only [Function.comp_apply, X0, Zof]
  by_cases hp : (ρ p).val < n
  · rw [dif_pos hp]
    have : Qinv (embOf h ρ) p = some ⟨(ρ p).val, hp⟩ :=
      (Qinv_eq_some _ _ _).2 (by rw [embOf_apply]; apply ρ.symm_apply_eq.2; ext; rfl)
    rw [this]; rfl
  · rw [dif_neg hp]
    rcases h' : Qinv (embOf h ρ) p with _ | i
    · rfl
    · exfalso
      have := (Qinv_eq_some _ _ _).1 h'
      rw [embOf_apply, Equiv.symm_apply_eq] at this
      apply hp; rw [← this]; simp
section lat
variable (I : Fin n → Elem w) (F : Word w → Bins j) (R : ℕ) (hnN : n ≤ N)
  [Nonempty (Fin n ↪ Fin N)]
abbrev Gam := {γ : Equiv.Perm (Fin n) // ∀ i, ¬ actI (M := N) R (SmallX.hvec F I) i → γ i = i}
instance instFlatX16 : Nonempty (Gam I F R (N := N)) := ⟨⟨1, fun _ _ => rfl⟩⟩
noncomputable instance instFlatX17 : Fintype (Gam I F R (N := N)) := by classical exact Subtype.fintype _
noncomputable def fL (l : Fin n ↪ Fin N) (τ : Equiv.Perm (Fin m₁)) : Fin m₁ → Elem w :=
  placeArr I (stpB m₁ R (SmallX.hvec F I) l) ∘ ⇑τ
noncomputable def LAT (Z : Fin N → Elem w) (ψ : Equiv.Perm (Fin N)) (y : Fin m₁ → Elem w) :
    PMF ((Fin n ↪ Fin N) × Equiv.Perm (Fin m₁)) :=
  (rsV (fun ρ : Equiv.Perm (Fin N) => X0 I ∘ ⇑ρ) Z).bind fun ρ' =>
    (PMF.uniformOfFintype (Gam I F R (N := N))).bind fun γ' =>
      (rsV (fL I F R (actE γ'.1 ((embOf hnN ρ').trans ψ.symm.toEmbedding))) y).map
        fun τ => (actE γ'.1 ((embOf hnN ρ').trans ψ.symm.toEmbedding), τ)
end lat
theorem uniform_bind_equiv {α β γ : Type} [Fintype α] [Nonempty α] [Fintype β] [Nonempty β]
    (e : α ≃ β) (F : β → PMF γ) :
    (PMF.uniformOfFintype α).bind (fun a => F (e a)) = (PMF.uniformOfFintype β).bind F := by
  rw [← OblivRAMLib.uniform_map_equiv e, PMF.bind_map]; rfl
theorem place_slot (I : Fin n → Elem w) {m : ℕ} (s : Fin m → Option (Fin n))
    (hs : ∀ p q i, s p = some i → s q = some i → p = q)
    (γ : {γ : Equiv.Perm (Fin n) // ∀ i, ¬ PlI s i → γ i = i}) :
    placeArr I (fun k => Option.map γ.1 (s k)) = placeArr I s ∘ ⇑(slotE s hs γ).1 := by
  funext k
  simp only [Function.comp_apply]
  unfold placeArr
  rw [slotE_spec s hs γ k]
abbrev FixT {m : ℕ} (x : Fin m → Elem w) : Type :=
  {π : Equiv.Perm (Fin m) // ∀ k, (x k).isSome = false → π k = k}
instance instFlatX18 {m : ℕ} (x : Fin m → Elem w) : Nonempty (FixT x) := ⟨⟨1, fun _ _ => rfl⟩⟩
noncomputable def fixE (I : Fin n → Elem w) {m : ℕ} (s : Fin m → Option (Fin n))
    (hI : ∀ k i, s k = some i → (I i).isSome = true) :
    {π : Equiv.Perm (Fin m) // ∀ k, ¬ OcS s k → π k = k} ≃ FixT (placeArr I s) :=
  Equiv.subtypeEquivRight fun π => forall_congr' fun k => by
    have : ¬ OcS s k ↔ (placeArr I s k).isSome = false := by
      unfold OcS placeArr
      rcases h : s k with _ | i
      · simp
      · simp [hI k i h]
    rw [this]
theorem bind_map_comm {α β γ : Type} (p : PMF α) (q : PMF β) (g : α → β → γ) :
    p.bind (fun a => q.map (g a)) = q.bind (fun b => p.map (fun a => g a b)) := by
  simp only [← PMF.bind_pure_comp]
  exact PMF.bind_comm _ _ _
section lat2
variable (I : Fin n → Elem w) (F : Word w → Bins j) (R : ℕ) [Nonempty (Fin n ↪ Fin N)]
noncomputable def gamE (l : Fin n ↪ Fin N) (hm : nAct (stR R (seqQ (SmallX.hvec F I) l)) ≤ m₁) :
    Gam I F R (N := N) ≃
      {γ : Equiv.Perm (Fin n) // ∀ i, ¬ PlI (stpB m₁ R (SmallX.hvec F I) l) i → γ i = i} :=
  Equiv.subtypeEquivRight fun γ => forall_congr' fun i => by
    rw [show PlI (stpB m₁ R (SmallX.hvec F I) l) i ↔ actI (M := N) R (SmallX.hvec F I) i from
      placed_stpB R (SmallX.hvec F I) m₁ l hm i]
variable {T₃ : Type} [Fintype T₃] [Nonempty T₃]
  (RDo : T₃ → (Fin m₁ → Elem w) → (Fin m₁ → Elem w))
  (h5 : ∀ x : Fin m₁ → Elem w, (PMF.uniformOfFintype (FixT x × T₃)).map (fun ω : FixT x × T₃ => RDo ω.2 (x ∘ ⇑ω.1.1)) =
      (PMF.uniformOfFintype (Equiv.Perm (Fin m₁))).map (fun π : Equiv.Perm (Fin m₁) => x ∘ ⇑π))
  (hm : ∀ Q : Fin n ↪ Fin N, nAct (stR R (seqQ (SmallX.hvec F I) Q)) ≤ m₁)
  (hinj : ∀ (Q : Fin n ↪ Fin N) p q i, stpB m₁ R (SmallX.hvec F I) Q p = some i →
      stpB m₁ R (SmallX.hvec F I) Q q = some i → p = q)
  (hI : ∀ (Q : Fin n ↪ Fin N) k i, stpB m₁ R (SmallX.hvec F I) Q k = some i → (I i).isSome = true)
include hm hinj in
theorem key_slot (l : Fin n ↪ Fin N) (γ : Gam I F R (N := N)) :
    placeArr I (stpB m₁ R (SmallX.hvec F I) ((actE γ.1).symm l)) =
      placeArr I (stpB m₁ R (SmallX.hvec F I) l) ∘
        ⇑(slotE _ (hinj l) (gamE I F R l (hm l) γ)).1 := by
  rw [← place_slot]
  congr 1
  set Q := (actE γ.1).symm l
  have hl : l = actE γ.1 Q := by simp [Q]
  have hγ : ∀ i, stR R (seqQ (SmallX.hvec F I) Q) (Q i) ≠ 1 → γ.1 i = i := fun i hi =>
    γ.2 i (fun ha => hi ((actI_iff R (SmallX.hvec F I) Q i).1 ha))
  have h := (layB_perm m₁ R (SmallX.hvec F I) Q γ.1 hγ (hm Q)).2
  rw [← hl] at h
  funext k
  show stpB m₁ R (SmallX.hvec F I) Q k = Option.map γ.1 (stpB m₁ R (SmallX.hvec F I) l k)
  rw [congrFun h k]
  rcases stpB m₁ R (SmallX.hvec F I) Q k with _ | i <;> simp
include h5 hm hinj hI in
theorem inner_unif (l : Fin n ↪ Fin N) :
    (PMF.uniformOfFintype (Gam I F R (N := N))).bind (fun γ => (PMF.uniformOfFintype T₃).bind fun t =>
      rsV (fL I F R l) (RDo t (placeArr I (stpB m₁ R (SmallX.hvec F I) ((actE γ.1).symm l))))) =
      PMF.uniformOfFintype (Equiv.Perm (Fin m₁)) := by
  set s := stpB m₁ R (SmallX.hvec F I) l
  set x := placeArr I s
  have hIl : ∀ k i, s k = some i → (I i).isSome = true := hI l
  let e : Gam I F R (N := N) ≃ FixT x :=
    (gamE I F R l (hm l)).trans ((slotE s (hinj l)).trans (fixE I s hIl))
  have he : ∀ γ, (e γ).1 = (slotE s (hinj l) (gamE I F R l (hm l) γ)).1 := fun _ => rfl
  simp_rw [key_slot I F R hm hinj l]
  have h1 : (PMF.uniformOfFintype (Gam I F R (N := N))).bind (fun γ => (PMF.uniformOfFintype T₃).bind fun t =>
      rsV (fL I F R l) (RDo t (x ∘ ⇑(slotE s (hinj l) (gamE I F R l (hm l) γ)).1))) =
      (PMF.uniformOfFintype (FixT x)).bind (fun π => (PMF.uniformOfFintype T₃).bind fun t =>
        rsV (fL I F R l) (RDo t (x ∘ ⇑π.1))) := by
    rw [← uniform_bind_equiv e]; rfl
  rw [h1]
  have h2 : (PMF.uniformOfFintype (FixT x)).bind (fun π => (PMF.uniformOfFintype T₃).bind fun t =>
        rsV (fL I F R l) (RDo t (x ∘ ⇑π.1))) =
      ((PMF.uniformOfFintype (FixT x × T₃)).map (fun ω : FixT x × T₃ => RDo ω.2 (x ∘ ⇑ω.1.1))).bind
        (rsV (fL I F R l)) := by
    rw [PerfORAM.uniform_prod_bind, PMF.bind_map, PMF.bind_bind]
    congr 1; funext π
    rw [PMF.bind_map]; rfl
  rw [h2, h5 x, PMF.bind_map]
  have h3 := rsV_bind (fL I F R l) (fun (_ : Fin m₁ → Elem w) (τ : Equiv.Perm (Fin m₁)) => PMF.pure τ)
  simp only [PMF.bind_pure] at h3
  exact h3
include h5 hm hinj hI in
theorem lat_unif :
    (PMF.uniformOfFintype (Fin n ↪ Fin N)).bind (fun Q => (PMF.uniformOfFintype T₃).bind fun t =>
      (PMF.uniformOfFintype (Gam I F R (N := N))).bind fun γ =>
        (rsV (fL I F R (actE γ.1 Q)) (RDo t (placeArr I (stpB m₁ R (SmallX.hvec F I) Q)))).map
          fun τ => (actE γ.1 Q, τ)) =
      PMF.uniformOfFintype ((Fin n ↪ Fin N) × Equiv.Perm (Fin m₁)) := by
  have e1 : ∀ Q : Fin n ↪ Fin N, ((PMF.uniformOfFintype T₃).bind fun t =>
      (PMF.uniformOfFintype (Gam I F R (N := N))).bind fun γ =>
        (rsV (fL I F R (actE γ.1 Q)) (RDo t (placeArr I (stpB m₁ R (SmallX.hvec F I) Q)))).map
          fun τ => (actE γ.1 Q, τ)) =
      (PMF.uniformOfFintype (Gam I F R (N := N))).bind fun γ => (PMF.uniformOfFintype T₃).bind fun t =>
        (rsV (fL I F R (actE γ.1 Q)) (RDo t (placeArr I (stpB m₁ R (SmallX.hvec F I) Q)))).map
          fun τ => (actE γ.1 Q, τ) := fun Q => PMF.bind_comm _ _ _
  simp_rw [e1]
  rw [PMF.bind_comm]
  have e2 : ∀ γ : Gam I F R (N := N), (PMF.uniformOfFintype (Fin n ↪ Fin N)).bind (fun Q =>
      (PMF.uniformOfFintype T₃).bind fun t =>
        (rsV (fL I F R (actE γ.1 Q)) (RDo t (placeArr I (stpB m₁ R (SmallX.hvec F I) Q)))).map
          fun τ => (actE γ.1 Q, τ)) =
      (PMF.uniformOfFintype (Fin n ↪ Fin N)).bind (fun l => (PMF.uniformOfFintype T₃).bind fun t =>
        (rsV (fL I F R l) (RDo t (placeArr I (stpB m₁ R (SmallX.hvec F I) ((actE γ.1).symm l))))).map
          fun τ => (l, τ)) := by
    intro γ
    rw [← uniform_bind_equiv (actE γ.1).symm]
    simp only [Equiv.apply_symm_apply]
  simp_rw [e2]
  rw [PMF.bind_comm]
  have e3 : ∀ l : Fin n ↪ Fin N, ((PMF.uniformOfFintype (Gam I F R (N := N))).bind fun γ =>
      (PMF.uniformOfFintype T₃).bind fun t =>
        (rsV (fL I F R l) (RDo t (placeArr I (stpB m₁ R (SmallX.hvec F I) ((actE γ.1).symm l))))).map
          fun τ => (l, τ)) = (PMF.uniformOfFintype (Equiv.Perm (Fin m₁))).map fun τ => (l, τ) := by
    intro l
    rw [← inner_unif I F R RDo h5 hm hinj hI l]
    simp only [PMF.map_bind]
  simp_rw [e3]
  rw [PerfORAM.uniform_prod_bind]
variable {Ω₁ S Tr : Type} [Fintype Ω₁] [Nonempty Ω₁]
noncomputable def latMu (hnN : n ≤ N) (Zout : Ω₁ → Fin N → Elem w)
    (Final : Ω₁ → Equiv.Perm (Fin N) → T₃ → S) (stOf : S → Fin m₁ → Elem w) :
    PMF (((Fin n ↪ Fin N) × Equiv.Perm (Fin m₁)) × S) :=
  (PMF.uniformOfFintype Ω₁).bind fun ω => (PMF.uniformOfFintype (Equiv.Perm (Fin N))).bind fun ψ =>
    (PMF.uniformOfFintype T₃).bind fun t =>
      (LAT I F R hnN (Zout ω) ψ (stOf (Final ω ψ t))).map fun lt => (lt, Final ω ψ t)
noncomputable def KfD (hnN : n ≤ N) (G : (Fin N → Option (Bins j)) → Equiv.Perm (Fin N))
    (TR : Equiv.Perm (Fin N) → Tr) (preZ : (Fin N → Elem w) → Equiv.Perm (Fin N) → (Fin m₁ → Elem w))
    (Z : Fin N → Elem w) : PMF (((Fin n ↪ Fin N) × Equiv.Perm (Fin m₁)) × Tr) :=
  (PMF.uniformOfFintype (Equiv.Perm (Fin N))).bind fun ψ => (PMF.uniformOfFintype T₃).bind fun t =>
    (LAT I F R hnN Z ψ (RDo t (preZ Z ψ))).map fun lt => (lt, TR (G (eOf F Z ψ) * ψ⁻¹))
noncomputable def K1 (hnN : n ≤ N) (G : (Fin N → Option (Bins j)) → Equiv.Perm (Fin N))
    (TR : Equiv.Perm (Fin N) → Tr) (preZ : (Fin N → Elem w) → Equiv.Perm (Fin N) → (Fin m₁ → Elem w))
    (Z : Fin N → Elem w) (ρ' : Equiv.Perm (Fin N)) : PMF (((Fin n ↪ Fin N) × Equiv.Perm (Fin m₁)) × Tr) :=
  (PMF.uniformOfFintype (Equiv.Perm (Fin N))).bind fun ψ => (PMF.uniformOfFintype T₃).bind fun t =>
    (PMF.uniformOfFintype (Gam I F R (N := N))).bind fun γ =>
      (rsV (fL I F R (actE γ.1 ((embOf hnN ρ').trans ψ.symm.toEmbedding))) (RDo t (preZ Z ψ))).map
        fun τ => ((actE γ.1 ((embOf hnN ρ').trans ψ.symm.toEmbedding), τ), TR (G (eOf F Z ψ) * ψ⁻¹))
noncomputable def JQ (TR : Equiv.Perm (Fin N) → Tr) (x : (Fin n ↪ Fin N) × Equiv.Perm (Fin N)) :
    PMF (((Fin n ↪ Fin N) × Equiv.Perm (Fin m₁)) × Tr) :=
  (PMF.uniformOfFintype T₃).bind fun t => (PMF.uniformOfFintype (Gam I F R (N := N))).bind fun γ =>
    (rsV (fL I F R (actE γ.1 x.1)) (RDo t (placeArr I (stpB m₁ R (SmallX.hvec F I) x.1)))).map
      fun τ => ((actE γ.1 x.1, τ), TR x.2)
noncomputable def AQ (Q : Fin n ↪ Fin N) : PMF ((Fin n ↪ Fin N) × Equiv.Perm (Fin m₁)) :=
  (PMF.uniformOfFintype T₃).bind fun t => (PMF.uniformOfFintype (Gam I F R (N := N))).bind fun γ =>
    (rsV (fL I F R (actE γ.1 Q)) (RDo t (placeArr I (stpB m₁ R (SmallX.hvec F I) Q)))).map
      fun τ => (actE γ.1 Q, τ)
include h5 hm hinj hI in
theorem lat_law (hnN : n ≤ N) (Zout : Ω₁ → Fin N → Elem w)
    (h2 : (PMF.uniformOfFintype Ω₁).map Zout =
      (PMF.uniformOfFintype (Equiv.Perm (Fin N))).map (fun ρ : Equiv.Perm (Fin N) => X0 I ∘ ⇑ρ))
    (G : (Fin N → Option (Bins j)) → Equiv.Perm (Fin N)) (TR : Equiv.Perm (Fin N) → Tr)
    (preZ : (Fin N → Elem w) → Equiv.Perm (Fin N) → (Fin m₁ → Elem w))
    (hpre : ∀ P ψ, preZ (Zof I P) ψ =
      placeArr I (stpB m₁ R (SmallX.hvec F I) (P.trans ψ.symm.toEmbedding)))
    (Final : Ω₁ → Equiv.Perm (Fin N) → T₃ → S) (stOf : S → Fin m₁ → Elem w) (trOf : S → Tr)
    (hst : ∀ ω ψ t, stOf (Final ω ψ t) = RDo t (preZ (Zout ω) ψ))
    (htr : ∀ ω ψ t, trOf (Final ω ψ t) = TR (G (eOf F (Zout ω) ψ) * ψ⁻¹)) :
    (latMu I F R hnN Zout Final stOf).map (fun x => (x.1, trOf x.2)) =
      (PMF.uniformOfFintype ((Fin n ↪ Fin N) × Equiv.Perm (Fin m₁))).bind
        (fun l => ((PMF.uniformOfFintype (Equiv.Perm (Fin N))).map TR).map fun t => (l, t)) := by
  have s1 : (latMu I F R hnN Zout Final stOf).map (fun x => (x.1, trOf x.2)) =
      (PMF.uniformOfFintype Ω₁).bind (fun ω => KfD I F R RDo hnN G TR preZ (Zout ω)) := by
    unfold latMu KfD
    simp only [PMF.map_bind, PMF.map_comp]
    refine congrArg (PMF.bind _) (funext fun ω => ?_)
    refine congrArg (PMF.bind _) (funext fun ψ => ?_)
    refine congrArg (PMF.bind _) (funext fun t => ?_)
    rw [hst]
    exact congrArg (fun f => PMF.map f _) (funext fun lt => by simp only [Function.comp_apply, htr])
  have s2 : (PMF.uniformOfFintype Ω₁).bind (fun ω => KfD I F R RDo hnN G TR preZ (Zout ω)) =
      (PMF.uniformOfFintype (Equiv.Perm (Fin N))).bind
        (fun ρ => KfD I F R RDo hnN G TR preZ (X0 I ∘ ⇑ρ)) := by
    calc (PMF.uniformOfFintype Ω₁).bind (fun ω => KfD I F R RDo hnN G TR preZ (Zout ω))
        = ((PMF.uniformOfFintype Ω₁).map Zout).bind (KfD I F R RDo hnN G TR preZ) := by
          rw [PMF.bind_map]; rfl
      _ = ((PMF.uniformOfFintype (Equiv.Perm (Fin N))).map
            (fun ρ : Equiv.Perm (Fin N) => X0 I ∘ ⇑ρ)).bind (KfD I F R RDo hnN G TR preZ) := by rw [h2]
      _ = _ := by rw [PMF.bind_map]; rfl
  have s3 : ∀ Z, KfD I F R RDo hnN G TR preZ Z =
      (rsV (fun ρ : Equiv.Perm (Fin N) => X0 I ∘ ⇑ρ) Z).bind (K1 I F R RDo hnN G TR preZ Z) := by
    intro Z
    unfold KfD K1 LAT
    simp only [PMF.map_bind, PMF.map_comp]
    simp_rw [PMF.bind_comm (PMF.uniformOfFintype T₃) (rsV (fun ρ : Equiv.Perm (Fin N) => X0 I ∘ ⇑ρ) Z)]
    rw [PMF.bind_comm (PMF.uniformOfFintype (Equiv.Perm (Fin N)))
      (rsV (fun ρ : Equiv.Perm (Fin N) => X0 I ∘ ⇑ρ) Z)]
    rfl
  have s4 : (PMF.uniformOfFintype (Equiv.Perm (Fin N))).bind
        (fun ρ => KfD I F R RDo hnN G TR preZ (X0 I ∘ ⇑ρ)) =
      (PMF.uniformOfFintype (Equiv.Perm (Fin N))).bind
        (fun ρ' => K1 I F R RDo hnN G TR preZ (X0 I ∘ ⇑ρ') ρ') := by
    simp_rw [s3]
    exact rsV_bind (fun ρ : Equiv.Perm (Fin N) => X0 I ∘ ⇑ρ) (K1 I F R RDo hnN G TR preZ)
  have s5 : ∀ ρ' : Equiv.Perm (Fin N), K1 I F R RDo hnN G TR preZ (X0 I ∘ ⇑ρ') ρ' =
      (PMF.uniformOfFintype (Equiv.Perm (Fin N))).bind (fun ψ => JQ I F R RDo TR
        ((embOf hnN ρ').trans ψ.symm.toEmbedding,
          G (seqQ (SmallX.hvec F I) ((embOf hnN ρ').trans ψ.symm.toEmbedding)) * ψ⁻¹)) := by
    intro ρ'
    rw [X0_embOf I hnN ρ']
    unfold K1 JQ
    simp only [hpre, eOf_Zof]
  have s6 : (PMF.uniformOfFintype (Equiv.Perm (Fin N))).bind
        (fun ρ' => K1 I F R RDo hnN G TR preZ (X0 I ∘ ⇑ρ') ρ') =
      (PMF.uniformOfFintype ((Fin n ↪ Fin N) × Equiv.Perm (Fin N))).bind
        (fun x => JQ I F R RDo TR (x.1.trans x.2.symm.toEmbedding,
          G (seqQ (SmallX.hvec F I) (x.1.trans x.2.symm.toEmbedding)) * x.2⁻¹)) := by
    simp_rw [s5]
    rw [PerfORAM.uniform_prod_bind, PMF.bind_bind, ← embOf_unif hnN, PMF.bind_map]
    refine congrArg (PMF.bind _) (funext fun P => ?_)
    simp only [Function.comp_apply]
    rw [PMF.bind_map]; rfl
  have s7 : (PMF.uniformOfFintype ((Fin n ↪ Fin N) × Equiv.Perm (Fin N))).bind
        (fun x => JQ I F R RDo TR (x.1.trans x.2.symm.toEmbedding,
          G (seqQ (SmallX.hvec F I) (x.1.trans x.2.symm.toEmbedding)) * x.2⁻¹)) =
      (PMF.uniformOfFintype ((Fin n ↪ Fin N) × Equiv.Perm (Fin N))).bind (JQ I F R RDo TR) := by
    conv_rhs => rw [← SmallX.PKey.key_law (fun Q => G (seqQ (SmallX.hvec F I) Q)), PMF.bind_map]
    rfl
  have s8 : ∀ x, JQ I F R RDo TR x = (AQ I F R RDo x.1).map (fun lt => (lt, TR x.2)) := by
    intro x
    unfold JQ AQ
    simp only [PMF.map_bind, PMF.map_comp]
    rfl
  have s9 : (PMF.uniformOfFintype ((Fin n ↪ Fin N) × Equiv.Perm (Fin N))).bind (JQ I F R RDo TR) =
      ((PMF.uniformOfFintype (Fin n ↪ Fin N)).bind (AQ I F R RDo)).bind
        (fun lt => (PMF.uniformOfFintype (Equiv.Perm (Fin N))).map (fun D => (lt, TR D))) := by
    rw [show JQ I F R RDo TR = fun x => (AQ I F R RDo x.1).map (fun lt => (lt, TR x.2)) from funext s8]
    rw [PerfORAM.uniform_prod_bind, PMF.bind_bind, PMF.bind_bind]
    refine congrArg (PMF.bind _) (funext fun Q => ?_)
    rw [PMF.bind_map]
    exact bind_map_comm (PMF.uniformOfFintype (Equiv.Perm (Fin N))) (AQ I F R RDo Q)
      (fun D lt => (lt, TR D))
  have s10 : (PMF.uniformOfFintype (Fin n ↪ Fin N)).bind (AQ I F R RDo) =
      PMF.uniformOfFintype ((Fin n ↪ Fin N) × Equiv.Perm (Fin m₁)) :=
    lat_unif I F R RDo h5 hm hinj hI
  rw [s1, s2, s4, s6, s7, s9, s10]
  refine congrArg (PMF.bind _) (funext fun l => ?_)
  rw [PMF.map_comp]; rfl
include h5 hm hinj in
theorem lat_supp (hnN : n ≤ N) (Zout : Ω₁ → Fin N → Elem w)
    (h2 : (PMF.uniformOfFintype Ω₁).map Zout =
      (PMF.uniformOfFintype (Equiv.Perm (Fin N))).map (fun ρ : Equiv.Perm (Fin N) => X0 I ∘ ⇑ρ))
    (preZ : (Fin N → Elem w) → Equiv.Perm (Fin N) → (Fin m₁ → Elem w))
    (hpre : ∀ P ψ, preZ (Zof I P) ψ =
      placeArr I (stpB m₁ R (SmallX.hvec F I) (P.trans ψ.symm.toEmbedding)))
    (Final : Ω₁ → Equiv.Perm (Fin N) → T₃ → S) (stOf : S → Fin m₁ → Elem w)
    (hst : ∀ ω ψ t, stOf (Final ω ψ t) = RDo t (preZ (Zout ω) ψ))
    (x : ((Fin n ↪ Fin N) × Equiv.Perm (Fin m₁)) × S) (hx : x ∈ (latMu I F R hnN Zout Final stOf).support) :
    ∃ (ω : Ω₁) (ψ : Equiv.Perm (Fin N)) (t : T₃) (P : Fin n ↪ Fin N), x.2 = Final ω ψ t ∧ Zout ω = Zof I P ∧
      layB m₁ R (SmallX.hvec F I) x.1.1 = layB m₁ R (SmallX.hvec F I) (P.trans ψ.symm.toEmbedding) ∧
      stOf x.2 = placeArr I (stpB m₁ R (SmallX.hvec F I) x.1.1) ∘ ⇑x.1.2 := by
  unfold latMu at hx
  simp only [PMF.mem_support_bind_iff, PMF.support_map, Set.mem_image] at hx
  obtain ⟨ω, -, ψ, -, t, -, lt, hlt, rfl⟩ := hx
  unfold LAT at hlt
  simp only [PMF.mem_support_bind_iff, PMF.support_map, Set.mem_image] at hlt
  obtain ⟨ρ', hρ', γ, -, τ, hτ, rfl⟩ := hlt
  have hZ : X0 I ∘ ⇑ρ' = Zout ω := by
    obtain ⟨ρ, hρ⟩ := range_of_map_eq _ _ h2 ω
    exact rsV_supp _ (Zout ω) ⟨ρ, hρ⟩ ρ' hρ'
  rw [X0_embOf I hnN ρ'] at hZ
  set P := embOf hnN ρ'
  set Q := P.trans ψ.symm.toEmbedding
  have hγ : ∀ i, stR R (seqQ (SmallX.hvec F I) Q) (Q i) ≠ 1 → γ.1 i = i := fun i hi =>
    γ.2 i (fun ha => hi ((actI_iff R (SmallX.hvec F I) Q i).1 ha))
  have hlay := layB_perm m₁ R (SmallX.hvec F I) Q γ.1 hγ (hm Q)
  refine ⟨ω, ψ, t, P, rfl, hZ.symm, hlay.1, ?_⟩
  have hy : stOf (Final ω ψ t) = RDo t (placeArr I (stpB m₁ R (SmallX.hvec F I) Q)) := by
    rw [hst, ← hZ, hpre]
  have hex : ∃ π : Equiv.Perm (Fin m₁),
      fL I F R (actE γ.1 Q) π = RDo t (placeArr I (stpB m₁ R (SmallX.hvec F I) Q)) := by
    set xQ := placeArr I (stpB m₁ R (SmallX.hvec F I) Q)
    have h1 : RDo t xQ ∈ ((PMF.uniformOfFintype (FixT xQ × T₃)).map
        (fun ω : FixT xQ × T₃ => RDo ω.2 (xQ ∘ ⇑ω.1.1))).support :=
      (PMF.mem_support_map_iff _ _ _).2 ⟨(⟨1, fun _ _ => rfl⟩, t), by simp, rfl⟩
    rw [h5 xQ, PMF.mem_support_map_iff] at h1
    obtain ⟨π, -, hπ⟩ := h1
    have hk := key_slot I F R hm hinj (actE γ.1 Q) γ
    rw [Equiv.symm_apply_apply] at hk
    refine ⟨(slotE _ (hinj (actE γ.1 Q)) (gamE I F R (actE γ.1 Q) (hm (actE γ.1 Q)) γ)).1 * π, ?_⟩
    rw [← hπ]
    show placeArr I (stpB m₁ R (SmallX.hvec F I) (actE γ.1 Q)) ∘ ⇑(_ * π) = xQ ∘ ⇑π
    rw [Equiv.Perm.coe_mul, ← Function.comp_assoc, ← hk]
  rw [hy] at hτ ⊢
  exact (rsV_supp (fL I F R (actE γ.1 Q)) _ hex τ hτ).symm
end lat2
end SmallX.PLaw2
end
section
namespace PerfORAM
open OblivCircuit Circ
def placeMap (m B S Q : ℕ) (a : ℕ) : ℕ :=
  if a < m then S + a else if a < m + B then Q + (a - m) else S + Q + m + B + a
theorem placeMap_inj (m B S Q : ℕ) (h : S + m ≤ Q ∨ Q + B ≤ S) : Function.Injective (placeMap m B S Q) := by
  intro a b hab
  unfold placeMap at hab
  split_ifs at hab <;> omega
end PerfORAM
end
section
namespace OptShuffleAux
open OblivCircuit OptCompact Finset
theorem uprob_true {Ω : Type*} [Fintype Ω] [Nonempty Ω] (E : Ω → Prop) (h : ∀ ω, E ω) :
    uprob E = 1 := by
  classical
  rw [uprob_eq, filter_true_of_mem (fun ω _ => h ω), card_univ]
  have : (0 : ℝ) < Fintype.card Ω := by exact_mod_cast Fintype.card_pos
  field_simp
def swapE (α β γ : Type*) : (α × β) × γ ≃ (α × γ) × β where
  toFun q := ((q.1.1, q.2), q.1.2)
  invFun q := ((q.1.1, q.2), q.1.2)
  left_inv _ := rfl
  right_inv _ := rfl
theorem rdPre_cost (w s n : ℕ) (mark : Word w → Bool) (hs : 0 < s) :
    (rdPre w s n mark hs).cost = 4 * n + 1 := by
  rw [rdPre, cost_append, cost_append, rdC1, rdC2, cntC_cost, sampC_cost]
  simp [rdC3, cost_cons, cost_nil, zeroGate]
  ring
theorem rdPre_arity (w s n : ℕ) (mark : Word w → Bool) (hs : 0 < s) :
    (rdPre w s n mark hs).MaxArity 8 :=
  maxArity_append (maxArity_mono (cntC_arity _ _ _ _ _ _ _ _) (by norm_num))
    (maxArity_append (maxArity_mono (sampC_arity _ _ _ _ _ _) (by norm_num))
      (maxArity_cons (by simp [zeroGate]) (fun g hg => by simp at hg)))
theorem rdPre_sample (w s n : ℕ) (mark : Word w → Bool) (hs : 0 < s) (hn : n < 2 ^ w) :
    (rdPre w s n mark hs).MaxSample (2 ^ w) :=
  maxSample_append (maxSample_of_det Nat.one_le_two_pow (cntC_det _ _ _ _ _ _ _ _))
    (maxSample_append (maxSample_mono (sampC_sample _ _ _ _ _ _) hn.le)
      (maxSample_cons (by simp [zeroGate]; exact Nat.one_le_two_pow) (fun g hg => by simp at hg)))
theorem intersperse_rd_of_dist (hdist : DistStmt) (w s n : ℕ) (hs : 0 < s)
    (mark : Word w → Bool) (hn : n < 2 ^ w) :
    ∃ c : Circuit (Word w), c.MaxArity 8 ∧ c.MaxSample (2 ^ w) ∧ c.cost ≤ 2 ^ 1002 * s * n ∧
      ∀ (dum : Rec w s) (x y : Fin n → Rec w s),
        (∀ i, mark (header hs (x i)) = false → x i = dum) →
        uprob (fun ω : {π : Equiv.Perm (Fin n) //
              ∀ i, mark (header hs (x i)) = false → π i = i} × c.Tape =>
            OptShuffle.output c ω.2 (x ∘ ω.1.1) = y) =
          uprob (fun π : Equiv.Perm (Fin n) => x ∘ π = y) := by
  rcases Nat.eq_zero_or_pos n with rfl | hn0
  · refine ⟨[], fun g hg => by simp at hg, fun g hg => by simp at hg, by simp [cost_nil], ?_⟩
    intro dum x y _
    have hxy : ∀ f : Fin 0 → Rec w s, f = y := fun f => funext fun i => i.elim0
    haveI : Nonempty {π : Equiv.Perm (Fin 0) //
        ∀ i, mark (header hs (x i)) = false → π i = i} := ⟨⟨1, fun _ _ => rfl⟩⟩
    rw [uprob_true _ (fun _ => hxy _), uprob_true _ (fun _ => hxy _)]
  obtain ⟨cd, hdet, har, hcost, σ, hσ⟩ := hdist w s n hs mark hn
  refine ⟨rdPre w s n mark hs ++ cd, maxArity_append (rdPre_arity w s n mark hs) har,
    maxSample_append (rdPre_sample w s n mark hs hn) (maxSample_of_det Nat.one_le_two_pow hdet),
    ?_, ?_⟩
  · rw [cost_append, rdPre_cost]
    have h2 : (2 : ℕ) ^ 1002 = 4 * 2 ^ 1000 := by
      rw [show 1002 = 2 + 1000 from rfl, pow_add]; norm_num
    have hK : 2 ≤ (2 : ℕ) ^ 1000 :=
      calc 2 = 2 ^ 1 := by norm_num
        _ ≤ 2 ^ 1000 := Nat.pow_le_pow_right (by norm_num) (by norm_num)
    have hsn : n ≤ s * n := Nat.le_mul_of_pos_left n hs
    rw [h2]
    generalize (2 : ℕ) ^ 1000 = K at *
    have h3 : 2 * n ≤ K * (s * n) := Nat.mul_le_mul hK hsn
    nlinarith
  intro dum x y hdum
  have hout : ∀ (x' : Fin n → Rec w s) (t : (rdPre w s n mark hs ++ cd).Tape),
      OptShuffle.output (rdPre w s n mark hs ++ cd) t x' =
        x' ∘ σ (fun i => mark (header hs (x' i)))
          (rdA w s n mark hs (tapeAppend _ _ t).1 (cnt fun i => mark (header hs (x' i)))) := by
    intro x' t
    unfold OptShuffle.output
    rw [run_append, run_rdPre w s n mark hs hn]
    refine (hσ x' _ ?_ _).1
    show cnt _ = cnt _
    rw [rdA, cnt_samp _ _ _ _ _ _ _ _ (cnt_le _)]
  set m : Fin n → Bool := fun i => mark (header hs (x i)) with hm
  set T := (rdPre w s n mark hs ++ cd).Tape
  set r := cnt m with hr
  have hrn : r ≤ n := cnt_le m
  let A : T → Fin n → Bool := fun t => rdA w s n mark hs (tapeAppend _ _ t).1 r
  have hcntA : ∀ t, cnt (A t) = cnt m := fun t => cnt_samp _ _ _ _ _ _ _ _ hrn
  have hout' : ∀ (π : FixF m) (t : T),
      OptShuffle.output (rdPre w s n mark hs ++ cd) t (x ∘ π.1) = x ∘ ⇑(π.1 * σ m (A t)) := by
    intro π t
    rw [hout]
    have hmπ : (fun i => mark (header hs ((x ∘ π.1) i))) = m := fixF_pres m π
    rw [hmπ, Equiv.Perm.coe_mul]
    rfl
  have hσ' : ∀ t, m ∘ σ m (A t) = A t := by
    intro t
    obtain ⟨t0⟩ := (inferInstance : Nonempty cd.Tape)
    have h := hσ x (A t) (by show cnt _ = cnt _; rw [hcntA]) t0
    have h2 := h.2.2
    rw [h.1] at h2
    funext i
    exact h2 i
  have hdummy : ∀ (π : FixF m) (δ : FixH m), x ∘ ⇑(π.1 * δ.1) = x ∘ π.1 := by
    intro π δ; funext i
    simp only [Function.comp, Equiv.Perm.mul_apply]
    by_cases hi : m i = true
    · rw [δ.2 i hi]
    · have hi' : m i = false := by simpa using hi
      have hd : m (δ.1 i) = false := by rw [← hi']; exact congrFun (fixH_pres m δ) i
      rw [π.2 _ hd, π.2 _ hi', hdum _ hd, hdum _ hi']
  haveI : Nonempty (FixH m) := ⟨⟨1, fun _ _ => rfl⟩⟩
  have step1 : uprob (fun ω : FixF m × T =>
      OptShuffle.output (rdPre w s n mark hs ++ cd) ω.2 (x ∘ ω.1.1) = y) =
      uprob (fun q : (FixF m × FixH m) × T => x ∘ ⇑(stabMul m q.1 * σ m (A q.2)) = y) := by
    calc uprob (fun ω : FixF m × T =>
          OptShuffle.output (rdPre w s n mark hs ++ cd) ω.2 (x ∘ ω.1.1) = y)
        = uprob (fun ω : FixF m × T => x ∘ ⇑(ω.1.1 * σ m (A ω.2)) = y) := by
          congr 1; funext ω; rw [hout']
      _ = uprob (fun q : (FixF m × T) × FixH m => x ∘ ⇑(q.1.1.1 * σ m (A q.1.2)) = y) :=
          (uprob_prod_irrel _).symm
      _ = uprob (fun q : (FixF m × FixH m) × T => x ∘ ⇑(q.1.1.1 * σ m (A q.2)) = y) :=
          (uprob_equiv (swapE _ _ _) _).symm
      _ = _ := by
          congr 1; funext q
          simp only [stabMul]
          rw [Equiv.Perm.coe_mul, Equiv.Perm.coe_mul, Equiv.Perm.coe_mul,
            ← Function.comp_assoc, ← Function.comp_assoc, ← Equiv.Perm.coe_mul, hdummy]
  change uprob (fun ω : FixF m × T =>
      OptShuffle.output (rdPre w s n mark hs ++ cd) ω.2 (x ∘ ω.1.1) = y) = _
  rw [step1]
  classical
  set K := (Fintype.card (rdC1 w s n mark hs).Tape *
      (r.factorial * (n - r).factorial * Fintype.card (rdC3 w s n).Tape)) *
        Fintype.card cd.Tape with hK
  have hK0 : 0 < K := by
    rw [hK]
    have := Nat.factorial_pos r
    have := Nat.factorial_pos (n - r)
    have : 0 < Fintype.card (rdC1 w s n mark hs).Tape := Fintype.card_pos
    have : 0 < Fintype.card (rdC3 w s n).Tape := Fintype.card_pos
    have : 0 < Fintype.card cd.Tape := Fintype.card_pos
    positivity
  have hA : ∀ B, cnt B = cnt m → (univ.filter fun t => A t = B).card = K := by
    intro B hB
    rw [card_filter_equiv_fst (tapeAppend (rdPre w s n mark hs) cd)
      (fun u => rdA w s n mark hs u r = B)]
    unfold rdA rdProj
    rw [card_filter_equiv_snd (tapeAppend (rdC1 w s n mark hs) (rdC2 w s n ++ rdC3 w s n))
      (fun v => samp w (s * n + n) (s * n) n 0 _ (tapeAppend (rdC2 w s n) (rdC3 w s n) v).1 r = B)]
    rw [card_filter_equiv_fst (tapeAppend (rdC2 w s n) (rdC3 w s n))
      (fun z => samp w (s * n + n) (s * n) n 0 _ z r = B)]
    rw [card_samp _ _ _ _ _ _ r B (by rw [hB])]
  exact uprob_comp_of_fiber _ K hK0
    (fiber_card m (stabMul m) (stabMul_inj m) (stabMul_pres m) (stabMul_surj m) A
      (fun B => σ m B) hσ' K hA) x y
end OptShuffleAux
end
section
namespace OptShuffleAux
open OblivCircuit OptCompact Finset
theorem card_rdA (w s n : ℕ) (mark : Word w → Bool) (hs : 0 < s) (r : ℕ)
    (B : Fin n → Bool) (hB : cnt B = r) :
    (univ.filter fun u : (rdPre w s n mark hs).Tape => rdA w s n mark hs u r = B).card =
      Fintype.card (rdC1 w s n mark hs).Tape *
        (r.factorial * (n - r).factorial * Fintype.card (rdC3 w s n).Tape) := by
  classical
  unfold rdA rdProj
  rw [card_filter_equiv_snd (tapeAppend (rdC1 w s n mark hs) (rdC2 w s n ++ rdC3 w s n))
    (fun v => samp w (s * n + n) (s * n) n 0 _ (tapeAppend (rdC2 w s n) (rdC3 w s n) v).1 r = B)]
  rw [card_filter_equiv_fst (tapeAppend (rdC2 w s n) (rdC3 w s n))
    (fun z => samp w (s * n + n) (s * n) n 0 _ z r = B)]
  rw [card_samp _ _ _ _ _ _ r B hB]
def itag (w n₀ : ℕ) (i : ℕ) : Word w := if i < n₀ then wnat w 1 else Word.zero w
def imark (w : ℕ) (h : Word w) : Bool := decide (h.val ≠ 0)
theorem itag_mark {w n₀ : ℕ} (hw : 1 < 2 ^ w) (i : ℕ) :
    imark w (itag w n₀ i) = decide (i < n₀) := by
  unfold imark itag
  split_ifs with h
  · simp [h, wnat_val hw]
  · simp [h, Word.zero]
theorem intersperse_of_dist (hdist : DistStmt) (w s n₀ n₁ : ℕ) (hs : 0 < s)
    (hn : n₀ + n₁ < 2 ^ w) :
    ∃ c : Circuit (Word w), c.MaxArity 8 ∧ c.MaxSample (2 ^ w) ∧
      c.cost ≤ 2 ^ 1002 * s * (n₀ + n₁) ∧
      ∀ (x y : Fin (n₀ + n₁) → Rec w s),
        uprob (fun ω : Equiv.Perm (Fin n₀) × Equiv.Perm (Fin n₁) × c.Tape =>
            OptShuffle.output c ω.2.2 (x ∘ OptShuffle.blockPerm ω.1 ω.2.1) = y) =
          uprob (fun π : Equiv.Perm (Fin (n₀ + n₁)) => x ∘ π = y) := by
  set n := n₀ + n₁ with hndef
  rcases Nat.eq_zero_or_pos n with hn0 | hn0
  · refine ⟨[], fun g hg => by simp at hg, fun g hg => by simp at hg, by simp [cost_nil], ?_⟩
    intro x y
    have hxy : ∀ f : Fin (n₀ + n₁) → Rec w s, f = y := fun f => funext fun i => by
      have := i.2; omega
    rw [uprob_true _ (fun _ => hxy _), uprob_true _ (fun _ => hxy _)]
  have hw : 1 < 2 ^ w := by omega
  have hs1 : 0 < s + 1 := by omega
  obtain ⟨cd, hdet, har, hcost, σ, hσ⟩ := hdist w (s + 1) n hs1 (imark w) hn
  let c : Circuit (Word w) := expandC w s n (itag w n₀) ++
    (rdPre w (s + 1) n (imark w) hs1 ++ (cd ++ compressC w s n))
  refine ⟨c, ?_, ?_, ?_, ?_⟩
  · exact maxArity_append (maxArity_mono (expandC_arity _ _ _ _) (by norm_num))
      (maxArity_append (rdPre_arity _ _ _ _ _)
        (maxArity_append har (maxArity_mono (copyC_arity _) (by norm_num))))
  · exact maxSample_append (maxSample_of_det Nat.one_le_two_pow (expandC_det _ _ _ _))
      (maxSample_append (rdPre_sample _ _ _ _ _ hn)
        (maxSample_append (maxSample_of_det Nat.one_le_two_pow hdet)
          (maxSample_of_det Nat.one_le_two_pow (copyC_det _))))
  · show Circuit.cost (expandC w s n (itag w n₀) ++
      (rdPre w (s + 1) n (imark w) hs1 ++ (cd ++ compressC w s n))) ≤ _
    rw [cost_append (expandC w s n (itag w n₀)), expandC_cost,
      cost_append (rdPre w (s + 1) n (imark w) hs1), rdPre_cost, cost_append cd, compressC_cost]
    have h2 : (2 : ℕ) ^ 1002 = 4 * 2 ^ 1000 := by
      rw [show 1002 = 2 + 1000 from rfl, pow_add]; norm_num
    have hK : 8 ≤ (2 : ℕ) ^ 1000 :=
      calc 8 = 2 ^ 3 := by norm_num
        _ ≤ 2 ^ 1000 := Nat.pow_le_pow_right (by norm_num) (by norm_num)
    have hsn : n ≤ s * n := Nat.le_mul_of_pos_left n hs
    rw [← hndef, h2]
    generalize (2 : ℕ) ^ 1000 = K at *
    have h3 : 8 * (s * n) ≤ K * (s * n) := Nat.mul_le_mul_right _ hK
    have h4 : K * (s + 1) * n ≤ 2 * (K * (s * n)) := by
      have : K * n ≤ K * (s * n) := Nat.mul_le_mul_left _ hsn
      nlinarith
    nlinarith
  intro x y
  set m := firstBlock n₀ n₁ with hm
  let T := c.Tape
  have hmarks : ∀ x' : Fin n → Rec w s,
      (fun i => imark w (header hs1 (tagged x' (itag w n₀) i))) = m := by
    intro x'; funext i
    simp only [header, tagged, Fin.cons_zero]
    show imark w (itag w n₀ i) = _
    rw [itag_mark hw]; rfl
  have hcm : cnt m = n₀ := by
    unfold cnt
    simp only [m, firstBlock, decide_eq_true_eq]
    exact card_fin_lt _ _ (by omega)
  have hn₀ : n₀ ≤ n := by omega
  let A : T → Fin n → Bool := fun t =>
    rdA w (s + 1) n (imark w) hs1
      ((tapeAppend (rdPre w (s + 1) n (imark w) hs1) (cd ++ compressC w s n)
        ((tapeAppend (expandC w s n (itag w n₀))
          (rdPre w (s + 1) n (imark w) hs1 ++ (cd ++ compressC w s n)) t).2)).1) n₀
  have hcntA : ∀ t, cnt (A t) = n₀ := fun t => cnt_samp _ _ _ _ _ _ _ _ hn₀
  have hcount : ∀ (x' : Fin n → Rec w s) (t : T),
      countMarked (fun r => imark w (header hs1 r)) (tagged x' (itag w n₀)) =
        (univ.filter fun i => A t i = true).card := by
    intro x' t
    show cnt _ = cnt _
    rw [hmarks, hcm, hcntA]
  have hout : ∀ (x' : Fin n → Rec w s) (t : T),
      OptShuffle.output c t x' = x' ∘ σ m (A t) := by
    intro x' t
    unfold OptShuffle.output
    show readRecs w s n 0 (Circuit.run (expandC w s n (itag w n₀) ++
      (rdPre w (s + 1) n (imark w) hs1 ++ (cd ++ compressC w s n))) t (loadRecs x')) = _
    rw [run_append (expandC w s n (itag w n₀)), run_expandC hs,
      run_append (rdPre w (s + 1) n (imark w) hs1), run_rdPre w (s + 1) n (imark w) hs1 hn,
      run_append cd, readRecs_compressC hs]
    rw [hmarks, hcm]
    have key : ∀ t3, readRecs w (s + 1) n 0 (cd.run t3 (loadRecsBits (tagged x' (itag w n₀)) (A t)))
        = tagged x' (itag w n₀) ∘ σ m (A t) := fun t3 => by
      have := (hσ _ (A t) (hcount x' t) t3).1; rwa [hmarks] at this
    rw [key]
    funext i j
    simp only [Function.comp, tagged, Fin.cons_succ]
  have hσ' : ∀ t, m ∘ σ m (A t) = A t := by
    intro t
    obtain ⟨t0⟩ := (inferInstance : Nonempty cd.Tape)
    have h := hσ (tagged x (itag w n₀)) (A t) (hcount x t) t0
    have h2 := h.2.2
    rw [h.1, hmarks] at h2
    funext i
    have h3 := h2 i
    simp only [Function.comp] at h3 ⊢
    rw [← h3]
    exact (congrFun (hmarks x) _).symm
  classical
  set K := Fintype.card (expandC w s n (itag w n₀)).Tape *
      ((Fintype.card (rdC1 w (s + 1) n (imark w) hs1).Tape *
        (n₀.factorial * (n - n₀).factorial * Fintype.card (rdC3 w (s + 1) n).Tape)) *
          Fintype.card (cd ++ compressC w s n).Tape) with hK
  have hK0 : 0 < K := by
    rw [hK]
    have := Nat.factorial_pos n₀
    have := Nat.factorial_pos (n - n₀)
    have : 0 < Fintype.card (expandC w s n (itag w n₀)).Tape := Fintype.card_pos
    have : 0 < Fintype.card (rdC1 w (s + 1) n (imark w) hs1).Tape := Fintype.card_pos
    have : 0 < Fintype.card (rdC3 w (s + 1) n).Tape := Fintype.card_pos
    have : 0 < Fintype.card (cd ++ compressC w s n).Tape := Fintype.card_pos
    positivity
  have hA : ∀ B, cnt B = cnt m → (univ.filter fun t => A t = B).card = K := by
    intro B hB
    rw [hcm] at hB
    rw [card_filter_equiv_snd (tapeAppend (expandC w s n (itag w n₀))
      (rdPre w (s + 1) n (imark w) hs1 ++ (cd ++ compressC w s n)))
      (fun v => rdA w (s + 1) n (imark w) hs1
        ((tapeAppend (rdPre w (s + 1) n (imark w) hs1) (cd ++ compressC w s n) v).1) n₀ = B)]
    rw [card_filter_equiv_fst (tapeAppend (rdPre w (s + 1) n (imark w) hs1)
      (cd ++ compressC w s n)) (fun u => rdA w (s + 1) n (imark w) hs1 u n₀ = B)]
    rw [card_rdA _ _ _ _ _ _ B hB]
  have step : uprob (fun ω : Equiv.Perm (Fin n₀) × Equiv.Perm (Fin n₁) × T =>
      OptShuffle.output c ω.2.2 (x ∘ OptShuffle.blockPerm ω.1 ω.2.1) = y) =
      uprob (fun q : (Equiv.Perm (Fin n₀) × Equiv.Perm (Fin n₁)) × T =>
        x ∘ ⇑(bP q.1 * σ m (A q.2)) = y) := by
    calc _ = uprob (fun ω : Equiv.Perm (Fin n₀) × Equiv.Perm (Fin n₁) × T =>
          x ∘ ⇑(bP (ω.1, ω.2.1) * σ m (A ω.2.2)) = y) := by
          congr 1; funext ω
          rw [hout, Equiv.Perm.coe_mul]
          rfl
      _ = _ := (uprob_equiv (Equiv.prodAssoc _ _ _) _).symm
  change uprob (fun ω : Equiv.Perm (Fin n₀) × Equiv.Perm (Fin n₁) × T =>
      OptShuffle.output c ω.2.2 (x ∘ OptShuffle.blockPerm ω.1 ω.2.1) = y) = _
  rw [step]
  exact uprob_comp_of_fiber _ K hK0
    (fiber_card m bP bP_inj bP_pres bP_surj A (fun B => σ m B) hσ' K hA) x y
end OptShuffleAux
end
section
set_option autoImplicit false
namespace SmallX.PPlace
open OblivCircuit PerfORAM PerfORAM.Circ
variable {w : ℕ}
noncomputable def placeC (c0 : Circuit (Word w)) (m B S Q : ℕ) (hd : S + m ≤ Q ∨ Q + B ≤ S) :
    Circuit (Word w) :=
  renC (cmpC c0 m) (placeMap m B S Q) (placeMap_inj m B S Q hd) ++ fillC Q B (Word.zero w)
def tapeOf (c0 : Circuit (Word w)) (m B S Q : ℕ) (hd : S + m ≤ Q ∨ Q + B ≤ S)
    (t : (placeC c0 m B S Q hd).Tape) : c0.Tape :=
  tapeRen _ _ c0 (tapeRen _ _ (cmpC c0 m) (PerfORAM.Circ.tapeAppend _ _ t).1)
theorem placeC_run (c0 : Circuit (Word w)) (s n B S Q : ℕ) (hs : 0 < s) (hB : c0.cost ≤ B)
    (hd : S + s * n ≤ Q ∨ Q + B ≤ S) (mem : ℕ → Word w)
    (hz : ∀ a, Q ≤ a → a < Q + B → mem a = Word.zero w) (t : (placeC c0 (s * n) B S Q hd).Tape) :
    Circuit.run (placeC c0 (s * n) B S Q hd) t mem =
      writeRecs mem S (OptShuffle.output c0 (tapeOf c0 (s * n) B S Q hd t) (readRecs w s n S mem)) := by
  classical
  have hinj := placeMap_inj (s * n) B S Q hd
  have hlt : ∀ g ∈ cmpC c0 (s * n), ∀ i, g.addr i < s * n + B := by
    intro g hg i; have := cmpC_addr_lt c0 (s * n) g hg i; omega
  set x := readRecs w s n S mem with hx
  set c1 := renC (cmpC c0 (s * n)) (placeMap (s * n) B S Q) hinj
  have hrun : Circuit.run (placeC c0 (s * n) B S Q hd) t mem =
      Circuit.run (fillC Q B (Word.zero w)) (PerfORAM.Circ.tapeAppend c1 _ t).2
        (Circuit.run c1 (PerfORAM.Circ.tapeAppend c1 _ t).1 mem) :=
    PerfORAM.Circ.run_append c1 _ t mem
  rw [hrun, run_fillC]
  funext a
  unfold writeRecs
  by_cases hf : Q ≤ a ∧ a < Q + B
  · rw [if_pos hf, dif_neg (by omega), hz a hf.1 hf.2]
  rw [if_neg hf]
  by_cases hA : S ≤ a ∧ a < S + s * n
  · rw [dif_pos hA]
    obtain ⟨b, rfl⟩ : ∃ b, a = S + b := ⟨a - S, by omega⟩
    have hb : b < s * n := by omega
    have e1 := congrFun (run_renC_img (placeMap (s * n) B S Q) hinj (cmpC c0 (s * n))
      (PerfORAM.Circ.tapeAppend _ _ t).1 mem) b
    have hpb : placeMap (s * n) B S Q b = S + b := by simp [placeMap, hb]
    simp only [hpb] at e1
    rw [e1, cmpC_spec c0 (s * n) (Word.zero w) _ _ (fun a h1 h2 => by
      apply hz
      · simp only [placeMap]; rw [if_neg (by omega), if_pos (by omega)]; omega
      · simp only [placeMap]; rw [if_neg (by omega), if_pos (by omega)]; omega) b hb]
    have hview : (fun b => if b < s * n then mem (placeMap (s * n) B S Q b) else Word.zero w) =
        loadRecs x := by
      rw [← readRecs_view_load hs]
      funext b; split_ifs with h
      · simp [placeMap, h, Nat.add_comm]
      · rfl
    rw [hview]
    unfold OptShuffle.output readRecs tapeOf
    congr 1
    have := Nat.div_add_mod b s
    simp only [Nat.add_sub_cancel_left, Nat.zero_add]; omega
  · rw [dif_neg hA]
    apply run_untouched
    intro g hg i heq
    simp only [c1, renC, List.mem_map] at hg
    obtain ⟨g', hg', rfl⟩ := hg
    have := hlt g' hg' i
    revert heq
    show placeMap _ _ _ _ (g'.addr i) ≠ a
    unfold placeMap; split_ifs <;> omega
theorem tapeOf_unif (c0 : Circuit (Word w)) (m B S Q : ℕ) (hd : S + m ≤ Q ∨ Q + B ≤ S) :
    (PMF.uniformOfFintype (placeC c0 m B S Q hd).Tape).map (tapeOf c0 m B S Q hd) =
      PMF.uniformOfFintype c0.Tape := by
  haveI : Nonempty c0.Tape := PerfORAM.tapeNe c0
  set c1 := renC (cmpC c0 m) (placeMap m B S Q) (placeMap_inj m B S Q hd)
  haveI : Nonempty c1.Tape := PerfORAM.tapeNe c1
  haveI : Nonempty (fillC Q B (Word.zero w)).Tape := PerfORAM.tapeNe _
  have e : tapeOf c0 m B S Q hd = (⇑((tapeRen _ _ (cmpC c0 m)).trans (tapeRen _ _ c0)) ∘ Prod.fst) ∘
      ⇑(PerfORAM.Circ.tapeAppend c1 (fillC Q B (Word.zero w))) := rfl
  rw [e]
  change (PMF.uniformOfFintype (Circuit.Tape (c1 ++ fillC Q B (Word.zero w)))).map _ = _
  rw [PerfORAM.map_uniform_equiv, ← PMF.map_comp, PerfORAM.uniform_map_fst]
  have := PerfORAM.map_uniform_equiv ((tapeRen (placeMap m B S Q) (placeMap_inj m B S Q hd)
    (cmpC c0 m)).trans (tapeRen _ _ c0)) id
  rw [PMF.map_id] at this
  exact this
theorem placeC_law (c0 : Circuit (Word w)) (s n B S Q : ℕ) (hs : 0 < s) (hB : c0.cost ≤ B)
    (hd : S + s * n ≤ Q ∨ Q + B ≤ S) (mem : ℕ → Word w)
    (hz : ∀ a, Q ≤ a → a < Q + B → mem a = Word.zero w) :
    PerfORAM.RunD (placeC c0 (s * n) B S Q hd) mem =
      (PMF.uniformOfFintype c0.Tape).map (fun t =>
        writeRecs mem S (OptShuffle.output c0 t (readRecs w s n S mem))) := by
  haveI : Nonempty c0.Tape := PerfORAM.tapeNe c0
  unfold PerfORAM.RunD
  have : (fun t => Circuit.run (placeC c0 (s * n) B S Q hd) t mem) =
      (fun t => writeRecs mem S (OptShuffle.output c0 t (readRecs w s n S mem))) ∘
        tapeOf c0 (s * n) B S Q hd := by
    funext t; exact placeC_run c0 s n B S Q hs hB hd mem hz t
  rw [this, ← PMF.map_comp, tapeOf_unif]
theorem placeC_res (c0 : Circuit (Word w)) (m B S Q : ℕ) (hd : S + m ≤ Q ∨ Q + B ≤ S)
    (hB : c0.cost ≤ B) (K M : ℕ) (hK : c0.MaxArity K) (hK1 : 1 ≤ K) (hM : c0.MaxSample M)
    (hM1 : 1 ≤ M) :
    (placeC c0 m B S Q hd).MaxArity K ∧ (placeC c0 m B S Q hd).MaxSample M ∧
    (placeC c0 m B S Q hd).cost ≤ 2 * B ∧
    (placeC c0 m B S Q hd).length ≤ c0.length + B ∧
    ∀ g ∈ placeC c0 m B S Q hd, ∀ i, (S ≤ g.addr i ∧ g.addr i < S + m) ∨
      (Q ≤ g.addr i ∧ g.addr i < Q + B) := by
  have hinj := placeMap_inj m B S Q hd
  have hlt : ∀ g ∈ cmpC c0 m, ∀ i, g.addr i < m + B := by
    intro g hg i; have := cmpC_addr_lt c0 m g hg i; omega
  refine ⟨fun g hg => ?_, fun g hg => ?_, ?_, ?_, fun g hg i => ?_⟩
  · rcases List.mem_append.mp hg with hg | hg
    · exact renC_arity (renC_arity hK _ _) _ _ g hg
    · exact (fillC_arity _ _ _ g hg).trans hK1
  · rcases List.mem_append.mp hg with hg | hg
    · exact renC_sample (renC_sample hM _ _) _ _ g hg
    · rw [fillC_det _ _ _ g hg]; exact hM1
  · unfold placeC
    rw [PerfORAM.Circ.cost_append, fillC_cost, renC_cost, cmpC_cost]; omega
  · unfold placeC
    rw [List.length_append, renC_length, cmpC_length]
    simp [fillC]
  · rcases List.mem_append.mp hg with hg | hg
    · simp only [renC, List.mem_map] at hg
      obtain ⟨g', hg', rfl⟩ := hg
      have := hlt g' hg' i
      have e : (renGate g' _ hinj).addr i = placeMap m B S Q (g'.addr i) := rfl
      rw [e]; unfold placeMap; split_ifs <;> omega
    · have := fillC_addr _ _ _ g hg i; omega
theorem map_apply_toReal {Ω Y : Type*} [Fintype Ω] [Nonempty Ω] (f : Ω → Y) (y : Y) :
    (((PMF.uniformOfFintype Ω).map f) y).toReal = uprob (fun ω => f ω = y) := by
  classical
  rw [PMF.map_apply, tsum_fintype]
  simp only [PMF.uniformOfFintype_apply]
  have : ∀ ω, (if y = f ω then (Fintype.card Ω : ENNReal)⁻¹ else 0) =
      if ω ∈ Finset.univ.filter (fun ω => f ω = y) then (Fintype.card Ω : ENNReal)⁻¹ else 0 := by
    intro ω; by_cases h : f ω = y <;> simp [h, eq_comm]
  simp_rw [this]
  rw [Finset.sum_ite_mem, Finset.univ_inter, Finset.sum_const, nsmul_eq_mul]
  unfold uprob
  rw [ENNReal.toReal_mul, ENNReal.toReal_inv, ENNReal.toReal_natCast, ENNReal.toReal_natCast,
    div_eq_mul_inv]
theorem map_of_uprob {Ω Ω' Y : Type*} [Fintype Ω] [Nonempty Ω] [Fintype Ω'] [Nonempty Ω']
    (f : Ω → Y) (g : Ω' → Y) (h : ∀ y, uprob (fun ω => f ω = y) = uprob (fun ω => g ω = y)) :
    (PMF.uniformOfFintype Ω).map f = (PMF.uniformOfFintype Ω').map g := by
  ext y
  have h1 := map_apply_toReal f y
  have h2 := map_apply_toReal g y
  rw [← ENNReal.toReal_eq_toReal_iff' (PMF.apply_ne_top _ _) (PMF.apply_ne_top _ _), h1, h2, h y]
end SmallX.PPlace
end
section
namespace PerfORAM.EmbedR
open OblivRAM OblivRAMLib
variable {w : ℕ}
abbrev Circ (w : ℕ) := OblivCircuit.Circuit (Word w)
abbrev G (w : ℕ) := OblivCircuit.Gate (Word w)
abbrev Rg (w : ℕ) := Regs w 1021
def iR : Fin (1021 + 3) := 1020
def iGh : Fin (1021 + 3) := 1021
def iJ : Fin (1021 + 3) := 1022
def iG : Fin (1021 + 3) := 1023
def idx (r : Rg w) : ℕ := (r iGh).val * 2 ^ w + (r iG).val
def vReg (j : ℕ) : Fin (1021 + 3) := ⟨(3 + j) % 1024, Nat.mod_lt _ (by norm_num)⟩
def vals (r : Rg w) (k : ℕ) : Fin k → Word w := fun i => r (vReg i)
def gateAt (c : Circ w) (i : ℕ) : Option (G w) := (c.drop i).head?
def Scratch (i : Fin (1021 + 3)) : Prop := (3 ≤ i.val ∧ i.val < 515) ∨ i = iR ∨ i = iJ
instance instFlatX19 : DecidablePred (Scratch) := fun i => by unfold Scratch; infer_instance
def KeptR (i : Fin (1021 + 3)) : Prop := ¬ Scratch i ∧ i ≠ iG ∧ i ≠ iGh
def setIdx (r : Rg w) (n : ℕ) : Rg w :=
  Function.update (Function.update r iG (Word.ofNat w (n % 2 ^ w))) iGh (Word.ofNat w (n / 2 ^ w))
def advance (r : Rg w) : Rg w := fun i =>
  if Scratch i then Word.zero w else setIdx r (idx r + 1) i
instance instFlatX20 (g : G w) : NeZero g.m := ⟨g.m_pos.ne'⟩
def rhoOf (g : G w) (r : Rg w) : Fin g.m :=
  if h : (r iR).val < g.m then ⟨_, h⟩ else ⟨0, g.m_pos⟩
def embedStep (c : Circ w) (r : Rg w) : Op w 1021 :=
  match gateAt c (idx r) with
  | none => .halt
  | some g =>
    if hj : (r iJ).val < g.k then
      .read (g.addr ⟨(r iJ).val, hj⟩)
        (fun v => Function.update (Function.update r (vReg (r iJ).val) v) iJ
          (Word.ofNat w ((r iJ).val + 1)))
    else if hk : (r iJ).val = g.k then
      .sample g.m g.m_pos (fun ρ => Function.update (Function.update r iR (Word.ofNat w ρ.val)) iJ
          (Word.ofNat w (g.k + 1)))
    else if hj2 : (r iJ).val < 2 * g.k + 1 then
      .write (g.addr ⟨(r iJ).val - g.k - 1, by omega⟩)
        (g.f (vals r g.k) (rhoOf g r) ⟨(r iJ).val - g.k - 1, by omega⟩)
        (Function.update r iJ (Word.ofNat w ((r iJ).val + 1)))
    else .sample 1 Nat.one_pos (fun _ => advance r)
section run
variable (c : Circ w) (M : Machine w 1021) (O : Oracle w) (Q : Rg w → Prop)
  (hQ : ∀ r r' : Rg w, (∀ i, KeptR i → r' i = r i) → Q r → Q r')
  (hM : ∀ r, Q r → gateAt c (idx r) ≠ none → M.step r = embedStep c r)
instance tapeNonempty : (d : Circ w) → Nonempty (OblivCircuit.Circuit.Tape d)
  | [] => ⟨PUnit.unit⟩
  | g :: d => ⟨(⟨0, g.m_pos⟩, (tapeNonempty d).some)⟩
end run
end PerfORAM.EmbedR
end
section
set_option autoImplicit false
namespace PerfORAM
open OblivCircuit
variable {W : Type}
def prune (c : Circuit W) : Circuit W := c.filter fun g => g.k ≠ 0
theorem apply_k0 (g : Gate W) (hg : g.k = 0) (mem : ℕ → W) (ρ : Fin g.m) : g.apply mem ρ = mem := by
  funext a
  unfold Gate.apply
  rw [dif_neg]
  rintro ⟨i, -⟩
  exact absurd i.2 (by omega)
theorem RunD_single (g : Gate W) (hg : g.k = 0) (mem : ℕ → W) : RunD [g] mem = PMF.pure mem :=
  RunD_det _ _ _ fun t => by simp [Circuit.run, apply_k0 g hg]
theorem RunD_prune : ∀ (c : Circuit W) (mem : ℕ → W), RunD (prune c) mem = RunD c mem := by
  intro c
  induction c with
  | nil => intro mem; rfl
  | cons g c ih =>
    intro mem
    by_cases hg : g.k = 0
    · have : prune (g :: c) = prune c := by simp [prune, hg]
      rw [this, ih, show g :: c = [g] ++ c from rfl, RunD_append, RunD_single g hg, PMF.pure_bind]
    · have : prune (g :: c) = [g] ++ prune c := by simp [prune, hg]
      rw [this, show g :: c = [g] ++ c from rfl, RunD_append, RunD_append]
      congr 1; funext m; exact ih m
theorem prune_cost : ∀ c : Circuit W, Circuit.cost (prune c) = Circuit.cost c := by
  intro c
  induction c with
  | nil => rfl
  | cons g c ih =>
    by_cases hg : g.k = 0
    · simp only [prune, List.filter_cons, hg, ne_eq, not_true_eq_false, decide_false] at ih ⊢
      simp [Circuit.cost, hg] at ih ⊢; exact ih
    · simp only [prune, List.filter_cons, hg, ne_eq, not_false_eq_true, decide_true] at ih ⊢
      simp [Circuit.cost] at ih ⊢; exact ih
theorem prune_length : ∀ c : Circuit W, (prune c).length ≤ Circuit.cost c := by
  intro c
  induction c with
  | nil => simp [prune]
  | cons g c ih =>
    by_cases hg : g.k = 0
    · simp only [prune, List.filter_cons, hg, ne_eq, not_true_eq_false, decide_false] at ih ⊢
      simp [Circuit.cost] at ih ⊢; omega
    · simp only [prune, List.filter_cons, hg, ne_eq, not_false_eq_true, decide_true] at ih ⊢
      simp [Circuit.cost] at ih ⊢; omega
theorem mem_prune {c : Circuit W} {g : Gate W} (h : g ∈ prune c) : g ∈ c := (List.mem_filter.mp h).1
end PerfORAM
end
section
set_option autoImplicit false
namespace SmallX.BM
open OblivRAM OblivRAMLib PerfORAM SmallX.EmbedR960 OblivRAMLib2 OblivHT
open OblivCircuit (Circuit uprob Rec readRecs loadRecs)
variable {w : ℕ}
def cpL (m Zb : ℕ) : List OptShuffleAux.CP :=
  (List.range m).filterMap fun a => if h : a ≠ Zb + a then some ⟨(a, Zb + a), h⟩ else none
theorem mem_cpL (m Zb : ℕ) (hZ : 0 < Zb) (p : OptShuffleAux.CP) :
    p ∈ cpL m Zb ↔ ∃ a, a < m ∧ p.1 = (a, Zb + a) := by
  unfold cpL
  rw [List.mem_filterMap]
  constructor
  · rintro ⟨a, ha, hp⟩
    split_ifs at hp with h
    · cases hp; exact ⟨a, List.mem_range.1 ha, rfl⟩
  · rintro ⟨a, ha, hp⟩
    refine ⟨a, List.mem_range.2 ha, ?_⟩
    rw [dif_pos (by omega)]
    congr 1; exact Subtype.ext hp.symm
theorem cpL_safe (m Zb : ℕ) (hZ : m ≤ Zb) (hZ0 : 0 < Zb) : OptShuffleAux.Safe (cpL m Zb) := by
  have h1 : (cpL m Zb).Pairwise (fun p q => p.1.1 < q.1.1) := by
    unfold cpL
    apply List.Pairwise.filterMap (R := fun a b => a < b)
    · intro a b hab x hx y hy
      split_ifs at hx hy with h1 h2
      cases hx; cases hy
      exact hab
    · exact List.pairwise_lt_range
  unfold OptShuffleAux.Safe
  refine h1.imp_of_mem ?_
  intro p q hp hq hpq
  obtain ⟨a, ha, hpa⟩ := (mem_cpL m Zb hZ0 p).1 hp
  obtain ⟨b, hb, hqb⟩ := (mem_cpL m Zb hZ0 q).1 hq
  rw [hpa, hqb] at hpq ⊢
  simp only at hpq ⊢
  omega
def cpC (m Zb : ℕ) : Circ w := OptShuffleAux.copyC (cpL m Zb)
theorem cpC_run (m Zb : ℕ) (hZ : m ≤ Zb) (hZ0 : 0 < Zb) (t : (cpC (w := w) m Zb).Tape) (mem : ℕ → Word w) :
    Circuit.run (cpC m Zb) t mem = fun x => if Zb ≤ x ∧ x < Zb + m then mem (x - Zb) else mem x := by
  funext x
  split_ifs with h
  · obtain ⟨a, rfl⟩ : ∃ a, x = Zb + a := ⟨x - Zb, by omega⟩
    have hp : (⟨(a, Zb + a), by omega⟩ : OptShuffleAux.CP) ∈ cpL m Zb :=
      (mem_cpL m Zb hZ0 _).2 ⟨a, by omega, rfl⟩
    have := OptShuffleAux.run_copyC_dst (W := Word w) (cpL m Zb) (cpL_safe m Zb hZ hZ0) t mem _ hp
    rw [show Zb + a - Zb = a by omega]; exact this
  · apply OptShuffleAux.run_copyC_other
    intro p hp
    obtain ⟨a, ha, hpa⟩ := (mem_cpL m Zb hZ0 p).1 hp
    rw [hpa]; simp only; omega
noncomputable def c0I (hdist : OptShuffleAux.DistStmt) (w n K : ℕ) : Circ w :=
  if h : n + (2 ^ K - n) < 2 ^ w then
    Classical.choose (OptShuffleAux.intersperse_of_dist hdist w 3 n (2 ^ K - n) (by norm_num) h)
  else []
theorem c0I_spec (hdist : OptShuffleAux.DistStmt) (n K : ℕ) (h : n + (2 ^ K - n) < 2 ^ w) :
    (c0I hdist w n K).MaxArity 8 ∧ (c0I hdist w n K).MaxSample (2 ^ w) ∧
      (c0I hdist w n K).cost ≤ 2 ^ 1002 * 3 * (n + (2 ^ K - n)) ∧
      ∀ (x y : Fin (n + (2 ^ K - n)) → Rec w 3),
        uprob (fun ω : Equiv.Perm (Fin n) × Equiv.Perm (Fin (2 ^ K - n)) × (c0I hdist w n K).Tape =>
            OptShuffle.output (c0I hdist w n K) ω.2.2 (x ∘ OptShuffle.blockPerm ω.1 ω.2.1) = y) =
          uprob (fun π : Equiv.Perm (Fin (n + (2 ^ K - n))) => x ∘ π = y) := by
  unfold c0I; rw [dif_pos h]
  exact Classical.choose_spec (OptShuffleAux.intersperse_of_dist hdist w 3 n (2 ^ K - n) (by norm_num) h)
def xJ {n : ℕ} (N : ℕ) (J : Fin n → Elem w) : Fin N → Rec w 3 :=
  fun i => if h : i.val < n then encElem (J ⟨i.val, h⟩) else fun _ => Word.zero w
def cpM {n : ℕ} (Zb : ℕ) (J : Fin n → Elem w) : Mem w :=
  fun x => if Zb ≤ x ∧ x < Zb + 3 * n then loadArr J (x - Zb) else loadArr J x
theorem loadArr_out {n : ℕ} (J : Fin n → Elem w) (a : ℕ) (ha : 3 * n ≤ a) : loadArr J a = Word.zero w := by
  unfold loadArr; rw [dif_neg (by omega)]
theorem readRecs_cpM {n : ℕ} (N Zb : ℕ) (hZ : 3 * n ≤ Zb) (J : Fin n → Elem w) :
    readRecs w 3 N Zb (cpM Zb J) = xJ N J := by
  funext i k
  unfold readRecs cpM xJ
  by_cases hi : i.val < n
  · rw [dif_pos hi, if_pos ⟨by omega, by have := k.2; omega⟩]
    unfold loadArr
    rw [dif_pos (by have := k.2; omega)]
    have e1 : Zb + 3 * i.val + k.val - Zb = 3 * i.val + k.val := by omega
    simp only [e1]
    have e2 : (3 * i.val + k.val) / 3 = i.val := by omega
    have e3 : (3 * i.val + k.val) % 3 = k.val := by omega
    simp only [e2, e3]
  · rw [dif_neg hi]
    split_ifs with h1
    · exact absurd h1.2 (by have := k.2; omega)
    · exact loadArr_out J _ (by omega)
noncomputable def c1C (hdist : OptShuffleAux.DistStmt) (n K Zb Q1 B1 : ℕ) : Circ w :=
  cpC (3 * n) Zb ++ (if hd : Zb + 3 * (n + (2 ^ K - n)) ≤ Q1 then
    PerfORAM.prune (PPlace.placeC (c0I hdist w n K) (3 * (n + (2 ^ K - n))) B1 Zb Q1 (Or.inl hd)) else [])
theorem c1_law (hdist : OptShuffleAux.DistStmt) {n : ℕ} (K Zb Q1 B1 : ℕ) (J : Fin n → Elem w)
    (hZ : 3 * n ≤ Zb) (hZ0 : 0 < Zb) (hd : Zb + 3 * (n + (2 ^ K - n)) ≤ Q1)
    (hB : (c0I hdist w n K).cost ≤ B1) :
    RunD (c1C hdist n K Zb Q1 B1) (loadArr J) =
      (PMF.uniformOfFintype (c0I hdist w n K).Tape).map (fun t =>
        writeRecs (cpM Zb J) Zb (OptShuffle.output (c0I hdist w n K) t (xJ (n + (2 ^ K - n)) J))) := by
  unfold c1C
  rw [dif_pos hd, RunD_append, RunD_det _ _ (cpM Zb J) (fun t => cpC_run (3 * n) Zb hZ hZ0 t _),
    PMF.pure_bind, PerfORAM.RunD_prune, PPlace.placeC_law (c0I hdist w n K) 3 (n + (2 ^ K - n)) B1 Zb Q1 (by norm_num) hB
      (Or.inl hd) (cpM Zb J) (fun a h1 h2 => by
        unfold cpM; rw [if_neg (by omega)]; exact loadArr_out J a (by omega)),
    readRecs_cpM _ Zb hZ J]
theorem decElem_encElem (hw : 1 ≤ w) (x : Elem w) : decElem (encElem x) = x := by
  have h1 : Word.ofNat w 1 ≠ Word.zero w := by
    intro h
    have := congrArg Fin.val h
    simp only [Word.ofNat, Word.zero] at this
    rw [Nat.mod_eq_of_lt (Nat.one_lt_two_pow (by omega))] at this
    exact absurd this (by norm_num)
  rcases x with _ | ⟨k, v⟩
  · unfold decElem encElem; rw [if_neg (Ne.symm h1)]
  · unfold decElem encElem; simp
noncomputable def Zout (hdist : OptShuffleAux.DistStmt) {n : ℕ} (K : ℕ) (I : Fin n → Elem w)
    (hN : n + (2 ^ K - n) = 2 ^ K)
    (ω : Equiv.Perm (Fin n) × Equiv.Perm (Fin (2 ^ K - n)) × (c0I hdist w n K).Tape) : Fin (2 ^ K) → Elem w :=
  fun p => decElem (OptShuffle.output (c0I hdist w n K) ω.2.2
    (xJ (n + (2 ^ K - n)) I ∘ OptShuffle.blockPerm ω.1 ω.2.1) (Fin.cast hN.symm p))
instance instNeTapeBM5 (c : Circ w) : Nonempty c.Tape := PerfORAM.tapeNe c
theorem zout_law (hdist : OptShuffleAux.DistStmt) (hw : 1 ≤ w) {n : ℕ} (K : ℕ) (I : Fin n → Elem w)
    (hN : n + (2 ^ K - n) = 2 ^ K) (hNw : n + (2 ^ K - n) < 2 ^ w) :
    (PMF.uniformOfFintype (Equiv.Perm (Fin n) × Equiv.Perm (Fin (2 ^ K - n)) × (c0I hdist w n K).Tape)).map
        (Zout hdist K I hN) =
      (PMF.uniformOfFintype (Equiv.Perm (Fin (2 ^ K)))).map
        (fun ρ : Equiv.Perm (Fin (2 ^ K)) => PLaw2.X0 I ∘ ⇑ρ) := by
  have hu := PPlace.map_of_uprob
    (fun ω : Equiv.Perm (Fin n) × Equiv.Perm (Fin (2 ^ K - n)) × (c0I hdist w n K).Tape =>
      OptShuffle.output (c0I hdist w n K) ω.2.2 (xJ (n + (2 ^ K - n)) I ∘ OptShuffle.blockPerm ω.1 ω.2.1))
    (fun π : Equiv.Perm (Fin (n + (2 ^ K - n))) => xJ (n + (2 ^ K - n)) I ∘ ⇑π)
    (fun y => (c0I_spec hdist n K hNw).2.2.2 _ y)
  have e1 : Zout hdist K I hN = (fun (y : Fin (n + (2 ^ K - n)) → Rec w 3) (p : Fin (2 ^ K)) =>
      decElem (y (Fin.cast hN.symm p))) ∘
      (fun ω : Equiv.Perm (Fin n) × Equiv.Perm (Fin (2 ^ K - n)) × (c0I hdist w n K).Tape =>
      OptShuffle.output (c0I hdist w n K) ω.2.2 (xJ (n + (2 ^ K - n)) I ∘ OptShuffle.blockPerm ω.1 ω.2.1)) := rfl
  rw [e1, ← PMF.map_comp, hu, PMF.map_comp]
  have e2 : (fun (y : Fin (n + (2 ^ K - n)) → Rec w 3) (p : Fin (2 ^ K)) =>
      decElem (y (Fin.cast hN.symm p))) ∘ (fun π : Equiv.Perm (Fin (n + (2 ^ K - n))) =>
        xJ (n + (2 ^ K - n)) I ∘ ⇑π) =
      (fun ρ : Equiv.Perm (Fin (2 ^ K)) => PLaw2.X0 I ∘ ⇑ρ) ∘ (finCongr hN).permCongr := by
    funext π p
    simp only [Function.comp_apply, Equiv.permCongr_apply, finCongr_apply, finCongr_symm, xJ, PLaw2.X0,
      Fin.coe_cast]
    split_ifs with h1
    · rw [decElem_encElem hw]
    · exact decElem_encElem hw none
  rw [e2, PerfORAM.map_uniform_equiv]
end SmallX.BM
end
section
set_option autoImplicit false
namespace SmallX.BM
open OblivRAM OblivRAMLib PerfORAM SmallX.EmbedR960 OblivRAMLib2 OblivHT
open OblivCircuit (Circuit uprob Rec readRecs loadRecs)
open SmallX.Pack SmallX.PORP SmallX.PPeel SmallX.PDbl SmallX.PGPipe SmallX.PRoute SmallX.PRank SmallX.PLay
open OblivRAMLib.CkPeel (nAct iter)
open SmallX.PPair (recG)
variable {w : ℕ}
theorem hsc_of {sc base : ℕ} (h : sc < base) : ∀ u, sc ≠ base + u := fun u => by omega
noncomputable def pfC (z β K sc base : ℕ) : Circ w :=
  if h : sc < base then porpC (2 * (z * 8)) (β - 1) sc K base (hsc_of h) ++ fld0C z β K base else []
noncomputable def gCx (z β K sc base R S0 : ℕ) : Circ w :=
  if h : sc < base then gC z β K base sc (hsc_of h) R S0 else []
noncomputable def c2C (z β K sc base R S0 : ℕ) : Circ w :=
  PerfORAM.prune (pfC z β K sc base ++ gCx z β K sc base R S0)
def bbF (P : BP w) (O : Oracle w) (m : Mem w) (p : Fin (2 ^ P.K)) (t : ℕ) : ℕ :=
  if fl P m p.val then (if t = 0 then hb0 P O m p.val else hb1 P O m p.val) else 0
def stF (P : BP w) (m : Mem w) (p : Fin (2 ^ P.K)) : ℕ := if fl P m p.val then 1 else 0
theorem Eh_eq (P : BP w) (O : Oracle w) (m : Mem w) (p : Fin (2 ^ P.K)) :
    Eh P O m p.val = pk (P.z * 8) 2 (hr P.z (bbF P O m) (stF P m) p) := rfl
noncomputable def wrR (P : BP w) (O : Oracle w) (m : Mem w) (ψ : Equiv.Perm (Fin (2 ^ P.K))) : Mem w :=
  wrF (P.z * 8) (2 ^ P.β) P.Hb (2 ^ (P.K + 1)) (fun x => pk P.z 6
      (recR (fun q t => bbF P O m (ψ q) t.val) (fun q => (ψ q).val) (fun q => stF P m (ψ q)) x)) m
noncomputable def m2F (P : BP w) (O : Oracle w) (m : Mem w) (R S0 : ℕ) (ψ : Equiv.Perm (Fin (2 ^ P.K))) :
    Mem w :=
  OptCompactLib.runD (gCx P.z P.β P.K (P.Hb - 1) P.Hb R S0) (wrR P O m ψ)
theorem gCx_det (z β K sc base R S0 : ℕ) (hβ : β ≤ K + 1) : (gCx (w := w) z β K sc base R S0).Deterministic := by
  unfold gCx; split_ifs with h
  · exact (PGCost.gC_res z β K base sc (hsc_of h) hβ R S0).1
  · exact OptCompactLib.det_nil
theorem c2_law (P : BP w) (O : Oracle w) (m : Mem w) (R S0 : ℕ) (hH : 0 < P.Hb) (hz : 1 ≤ P.z)
    (hβ1 : 1 ≤ P.β) (hβK : P.β ≤ P.K + 1) (hKw : P.K < w) (hbw : P.z * 8 * 2 ^ P.β ≤ w)
    (hsc : m (P.Hb - 1) = Word.zero w) :
    RunD (c2C P.z P.β P.K (P.Hb - 1) P.Hb R S0) (hmem P O m (2 ^ P.K)) =
      (PMF.uniformOfFintype (Equiv.Perm (Fin (2 ^ P.K)))).map (m2F P O m R S0) := by
  have h : P.Hb - 1 < P.Hb := by omega
  unfold c2C
  rw [PerfORAM.RunD_prune, RunD_append]
  have e1 : hmem P O m (2 ^ P.K) = wrF (2 * (P.z * 8)) (2 ^ (P.β - 1)) P.Hb (2 ^ P.K)
      (fun p => pk (P.z * 8) 2 (hr P.z (bbF P O m) (stF P m) p)) m := by
    unfold hmem; congr 1; funext p; simp [hv, Eh_eq]
  have e2 : pfC (w := w) P.z P.β P.K (P.Hb - 1) P.Hb = porpC (2 * (P.z * 8)) (P.β - 1) (P.Hb - 1) P.K P.Hb
      (hsc_of h) ++ fld0C P.z P.β P.K P.Hb := by unfold pfC; rw [dif_pos h]
  rw [e1, e2, orp_map_law P.z P.β P.K P.Hb (P.Hb - 1) (hsc_of h) hz hβ1 hβK hKw hbw _ _ m hsc,
    PMF.bind_map]
  rw [← PMF.bind_pure_comp]
  congr 1; funext ψ
  simp only [Function.comp_apply]
  exact RunD_det _ _ _ (fun t => OptCompactLib.run_eq_runD _ (gCx_det _ _ _ _ _ _ _ hβK) t _)
def Zm (P : BP w) (m : Mem w) : Fin (2 ^ P.K) → Elem w :=
  fun p => decElem (fun c => m (P.Zb + 3 * p.val + c.val))
theorem bb_eq (P : BP w) (O : Oracle w) (m : Mem w) (ψ : Equiv.Perm (Fin (2 ^ P.K))) (q : Fin (2 ^ P.K))
    (t : Fin 2) : bbF P O m (ψ q) t.val = bq (PLaw2.eOf (TwoChoice.hsh P.j O) (Zm P m) ψ) q t := by
  unfold bbF bq PLaw2.eOf Zm decElem fl hb0 hb1
  by_cases h : m (P.Zb + 3 * (ψ q).val) = Word.ofNat w 1
  · have h' : m (P.Zb + 3 * (ψ q).val + (0 : Fin 3).val) = Word.ofNat w 1 := by simpa using h
    simp only [h', if_true, Option.map_some, TwoChoice.hsh]
    simp only [wd, h, decide_true, if_true]
    fin_cases t <;> simp
  · have h' : ¬ m (P.Zb + 3 * (ψ q).val + (0 : Fin 3).val) = Word.ofNat w 1 := by simpa using h
    simp only [h', if_false, Option.map_none]
    simp only [wd, h, decide_false]
    rfl
theorem st_eq (P : BP w) (m : Mem w) (F : Word w → Bins P.j) (ψ : Equiv.Perm (Fin (2 ^ P.K)))
    (q : Fin (2 ^ P.K)) : stF P m (ψ q) = st0 (PLaw2.eOf F (Zm P m) ψ) q := by
  unfold stF st0 PLaw2.eOf Zm decElem fl
  by_cases h : m (P.Zb + 3 * (ψ q).val) = Word.ofNat w 1
  · have h' : m (P.Zb + 3 * (ψ q).val + (0 : Fin 3).val) = Word.ofNat w 1 := by simpa using h
    simp [wd, h, h']
  · have h' : ¬ m (P.Zb + 3 * (ψ q).val + (0 : Fin 3).val) = Word.ofNat w 1 := by simpa using h
    simp [wd, h, h']
theorem m2F_wr (P : BP w) (O : Oracle w) (m : Mem w) (R m₁ : ℕ) (ψ : Equiv.Perm (Fin (2 ^ P.K)))
    (hH : 0 < P.Hb) (hβ1 : 1 ≤ P.β) (hβK : P.β ≤ P.K + 1) (hbw : P.z * 8 * 2 ^ P.β ≤ w)
    (hKz : 2 ^ (P.K + 1) < 2 ^ P.z) (hZ8 : 8 ≤ 2 ^ P.z) (hjz : P.j ≤ P.z)
    (hsc : m (P.Hb - 1) = Word.zero w)
    (hm : nAct (stR R (PLaw2.eOf (TwoChoice.hsh P.j O) (Zm P m) ψ)) ≤ m₁)
    (hK : 3 * 2 ^ P.j + m₁ ≤ 2 ^ P.K) :
    ∃ σ : Equiv.Perm (Fin (2 ^ (P.K + 1))), (∀ p : Fin (2 ^ (P.K + 1)), p.val < 2 ^ P.K →
        (σ p).val % 2 = 0 ∧ (ψ (qOf (σ p))).val = p.val) ∧
      m2F P O m R (3 * 2 ^ P.j) ψ = wrF (P.z * 8) (2 ^ P.β) P.Hb (2 ^ (P.K + 1))
      (fun p => pk P.z 6 (recG (stR R (PLaw2.eOf (TwoChoice.hsh P.j O) (Zm P m) ψ))
        (tgtQ (3 * 2 ^ P.j) (bq (PLaw2.eOf (TwoChoice.hsh P.j O) (Zm P m) ψ))
          (stR R (PLaw2.eOf (TwoChoice.hsh P.j O) (Zm P m) ψ))) (fun q => (ψ q).val) (σ p))) m := by
  set e := PLaw2.eOf (TwoChoice.hsh P.j O) (Zm P m) ψ with he
  have hsc' : P.Hb - 1 < P.Hb := by omega
  have hbn : (fun q (t : Fin 2) => bbF P O m (ψ q) t.val) = bq e := by
    funext q t; exact bb_eq P O m ψ q t
  have hst0 : (fun q => stF P m (ψ q)) = st0 e := by funext q; exact st_eq P m _ ψ q
  have hit : iter (bq e) R (st0 e) = stR R e := rfl
  obtain ⟨htg, hreal, -, -⟩ := PTgt.tgt_good R m₁ e hm hK
  have hbz : ∀ q t, bq e q t < 2 ^ P.z := by
    intro q t
    have : bq e q t < 2 ^ P.j := by
      unfold bq; rcases e q with _ | ⟨a, b⟩
      · exact Nat.two_pow_pos _
      · simp only; split_ifs
        · exact a.2
        · exact b.2
    exact lt_of_lt_of_le this (Nat.pow_le_pow_right (by norm_num) hjz)
  obtain ⟨σ, hσ, hrun⟩ := g_wr (K := P.K) P.z P.β P.Hb (P.Hb - 1) (hsc_of hsc') R (3 * 2 ^ P.j) hβ1 hβK hbw hKz
    hZ8 (bq e) (fun q => (ψ q).val) (st0 e) hbz (fun q => (ψ q).2)
    (fun q q' h => ψ.injective (Fin.ext h)) (fun q => by unfold st0; split_ifs <;> omega)
    (by rw [hit]; exact htg) (by rw [hit]; exact hreal) m hsc
  have hm2 : m2F P O m R (3 * 2 ^ P.j) ψ = wrF (P.z * 8) (2 ^ P.β) P.Hb (2 ^ (P.K + 1))
      (fun p => pk P.z 6 (recG (stR R e) (tgtQ (3 * 2 ^ P.j) (bq e) (stR R e)) (fun q => (ψ q).val) (σ p))) m := by
    unfold m2F wrR gCx
    rw [dif_pos hsc', hbn, hst0]
    exact hrun
  exact ⟨σ, hσ, hm2⟩
theorem dOf_m2 (P : BP w) (O : Oracle w) (m : Mem w) (R m₁ : ℕ) (ψ : Equiv.Perm (Fin (2 ^ P.K)))
    (hH : 0 < P.Hb) (hβ1 : 1 ≤ P.β) (hβK : P.β ≤ P.K + 1) (hbw : P.z * 8 * 2 ^ P.β ≤ w)
    (hKz : 2 ^ (P.K + 1) < 2 ^ P.z) (hZ8 : 8 ≤ 2 ^ P.z) (hjz : P.j ≤ P.z)
    (hsc : m (P.Hb - 1) = Word.zero w)
    (hm : nAct (stR R (PLaw2.eOf (TwoChoice.hsh P.j O) (Zm P m) ψ)) ≤ m₁)
    (hK : 3 * 2 ^ P.j + m₁ ≤ 2 ^ P.K) (p : Fin (2 ^ P.K)) :
    dOf P (m2F P O m R (3 * 2 ^ P.j) ψ) p.val =
      gS (stR R (PLaw2.eOf (TwoChoice.hsh P.j O) (Zm P m) ψ))
        (tgtQ (3 * 2 ^ P.j) (bq (PLaw2.eOf (TwoChoice.hsh P.j O) (Zm P m) ψ))
          (stR R (PLaw2.eOf (TwoChoice.hsh P.j O) (Zm P m) ψ))) (fun q => (ψ q).val) (ψ.symm p) := by
  set e := PLaw2.eOf (TwoChoice.hsh P.j O) (Zm P m) ψ with he
  have hit : iter (bq e) R (st0 e) = stR R e := rfl
  obtain ⟨htg, hreal, -, -⟩ := PTgt.tgt_good R m₁ e hm hK
  obtain ⟨σ, hσ, hm2⟩ := m2F_wr P O m R m₁ ψ hH hβ1 hβK hbw hKz hZ8 hjz hsc hm hK
  have hpK : p.val < 2 ^ (P.K + 1) := lt_of_lt_of_le p.2 (Nat.pow_le_pow_right (by norm_num) (by omega))
  have hpv := congrFun (pv_wrF (P.z * 8) (2 ^ P.β) P.Hb (2 ^ (P.K + 1)) (Nat.two_pow_pos _) hbw
    (fun p => pk P.z 6 (recG (stR R e) (tgtQ (3 * 2 ^ P.j) (bq e) (stR R e)) (fun q => (ψ q).val) (σ p)))
    (fun _ => lt_of_lt_of_le (pk_lt _ _ _) (Nat.pow_le_pow_right (by norm_num) (by omega))) m) ⟨p.val, hpK⟩
  rw [← hm2] at hpv
  unfold dOf slotOf
  unfold pv at hpv
  simp only at hpv
  rw [hpv, ent_pk P.z 6 _ 3 (by norm_num)]
  obtain ⟨hev, hP⟩ := hσ ⟨p.val, hpK⟩ p.2
  set y := σ ⟨p.val, hpK⟩
  have hq : qOf y = ψ.symm p := by
    rw [Equiv.eq_symm_apply]; exact Fin.ext hP
  have hy : y = itm (qOf y) := Fin.ext (by simp only [itm, qOf]; omega)
  have hlt := gS_lt (stR R e) (tgtQ (3 * 2 ^ P.j) (bq e) (stR R e)) (fun q => (ψ q).val)
    (fun q => by rw [← hit]; exact iter_le3 _ _ (fun q => by unfold st0; split_ifs <;> omega) R q)
    (by rw [← hit]; exact htg) (by rw [← hit]; exact hreal) (ψ.symm p)
  have hg : recG (stR R e) (tgtQ (3 * 2 ^ P.j) (bq e) (stR R e)) (fun q => (ψ q).val) y 3 =
      gS (stR R e) (tgtQ (3 * 2 ^ P.j) (bq e) (stR R e)) (fun q => (ψ q).val) (ψ.symm p) := by
    unfold gS; rw [← hq, ← hy]
  have hKz' : 2 ^ P.K < 2 ^ P.z := lt_trans (Nat.pow_lt_pow_right (by norm_num) (by omega)) hKz
  rw [hg, Nat.mod_eq_of_lt (lt_trans hlt hKz')]
end SmallX.BM
end
section
set_option autoImplicit false
namespace SmallX.BM
open OblivRAM OblivRAMLib PerfORAM SmallX.EmbedR960 OblivRAMLib2 OblivHT
variable {w : ℕ}
section spec
variable (P : BP w) (m : Mem w) (D : ℕ → ℕ)
def cntF : ℕ → ℕ
  | 0 => 0
  | q + 1 => cntF q + if m (P.Zb + 3 * q) = wd w 1 then 1 else 0
def Wr (p a : ℕ) : Prop :=
  (∃ c, c < 3 ∧ a = phy P (D p) + c) ∨ (D p < P.S0 ∧ a = P.T0 + 4 * D p + 3)
variable (hDlt : ∀ p, p < 2 ^ P.K → D p < 2 ^ P.K)
  (hDinj : ∀ p p', p < 2 ^ P.K → p' < 2 ^ P.K → D p = D p' → p = p')
  (hS0 : P.S0 ≤ 2 ^ P.K) (hSB : P.SB + 3 * (2 ^ P.K - P.S0) ≤ P.T0)
include hDlt hSB in
theorem wr_range (p a : ℕ) (hp : p < 2 ^ P.K) (h : Wr P D p a) : P.SB ≤ a ∧ a < P.T0 + 4 * P.S0 := by
  have := hDlt p hp
  rcases h with ⟨c, hc, rfl⟩ | ⟨hd, rfl⟩
  · unfold phy; split_ifs with h1
    · omega
    · omega
  · omega
include hDlt hDinj hSB in
theorem wr_disj (p p' a : ℕ) (hp : p < 2 ^ P.K) (hp' : p' < 2 ^ P.K) (h : Wr P D p a) (h' : Wr P D p' a) :
    p = p' := by
  apply hDinj p p' hp hp'
  have h1 := hDlt p hp
  have h2 := hDlt p' hp'
  rcases h with ⟨c, hc, rfl⟩ | ⟨hd, rfl⟩ <;> rcases h' with ⟨c', hc', he⟩ | ⟨hd', he⟩ <;>
    unfold phy at * <;> first | omega | (split_ifs at * <;> omega)
variable (hZ : P.T0 + 4 * P.S0 ≤ P.Zb) (hHb : P.Zb + 3 * 2 ^ P.K ≤ P.Hb)
  (hD : ∀ p, p < 2 ^ P.K → dOf P m p = D p)
theorem wrIt_apply (p c0 : ℕ) (mm : Mem w) (a : ℕ) :
    wrIt P p c0 mm a =
      if dOf P mm p < P.S0 ∧ a = P.T0 + 4 * dOf P mm p + 3 then wd w c0
      else if a = phy P (dOf P mm p) + 2 then mm (P.Zb + 3 * p + 2)
      else if a = phy P (dOf P mm p) + 1 then mm (P.Zb + 3 * p + 1)
      else if a = phy P (dOf P mm p) then mm (P.Zb + 3 * p)
      else mm a := by
  unfold wrIt
  by_cases hS : dOf P mm p < P.S0
  · rw [if_pos hS]
    simp only [Function.update_apply, hS, true_and]
  · rw [if_neg hS]
    simp only [Function.update_apply, hS, false_and, if_false]
include hDlt hDinj hSB hZ hHb hD in
theorem rSt_spec : ∀ q, q ≤ 2 ^ P.K →
    (∀ a, (∀ p, p < q → ¬ Wr P D p a) → (rSt P m q).1 a = m a) ∧
    (∀ p, p < q → ∀ c, c < 3 → (rSt P m q).1 (phy P (D p) + c) = m (P.Zb + 3 * p + c)) ∧
    (∀ p, p < q → D p < P.S0 → (rSt P m q).1 (P.T0 + 4 * D p + 3) = wd w (cntF P m p)) ∧
    (rSt P m q).2 = cntF P m q
  | 0, _ => ⟨fun a _ => rfl, fun p hp => absurd hp (Nat.not_lt_zero _),
      fun p hp => absurd hp (Nat.not_lt_zero _), rfl⟩
  | q + 1, hq => by
    obtain ⟨i1, i2, i3, i4⟩ := rSt_spec q (by omega)
    have hqK : q < 2 ^ P.K := by omega
    set mq := (rSt P m q).1 with hmq
    have rd : ∀ a, P.T0 + 4 * P.S0 ≤ a → mq a = m a := fun a ha =>
      i1 a (fun p hp hw => by have := (wr_range P D hDlt hSB p a (by omega) hw).2; omega)
    have hdq : dOf P mq q = D q := by
      have hle : P.T0 + 4 * P.S0 ≤ P.Hb + q / 2 ^ P.β :=
        le_trans (by omega : P.T0 + 4 * P.S0 ≤ P.Hb) (Nat.le_add_right _ _)
      rw [← hD q hqK]; unfold dOf; rw [rd _ hle]
    have hx : ∀ c, c < 3 → mq (P.Zb + 3 * q + c) = m (P.Zb + 3 * q + c) := fun c hc =>
      rd _ (by omega)
    have h0 : mq (P.Zb + 3 * q) = m (P.Zb + 3 * q) := by simpa using hx 0 (by norm_num)
    have hs : rSt P m (q + 1) = rIt P q (rSt P m q) := rfl
    have hm1 : ∀ a, (rSt P m (q + 1)).1 a =
        if D q < P.S0 ∧ a = P.T0 + 4 * D q + 3 then wd w (rSt P m q).2
        else if a = phy P (D q) + 2 then m (P.Zb + 3 * q + 2)
        else if a = phy P (D q) + 1 then m (P.Zb + 3 * q + 1)
        else if a = phy P (D q) then m (P.Zb + 3 * q)
        else mq a := by
      intro a
      rw [hs]
      show wrIt P q (rSt P m q).2 mq a = _
      rw [wrIt_apply, hdq, hx 2 (by norm_num), hx 1 (by norm_num), h0]
    have hc1 : (rSt P m (q + 1)).2 = (rSt P m q).2 + if mq (P.Zb + 3 * q) = wd w 1 then 1 else 0 := by
      rw [hs]; rfl
    have notq : ∀ a, ¬ Wr P D q a → (rSt P m (q + 1)).1 a = mq a := by
      intro a ha
      rw [hm1]
      rw [if_neg (fun h => ha (Or.inr h)), if_neg (fun h => ha (Or.inl ⟨2, by norm_num, h⟩)),
        if_neg (fun h => ha (Or.inl ⟨1, by norm_num, h⟩)),
        if_neg (fun h => ha (Or.inl ⟨0, by norm_num, by simpa using h⟩))]
    refine ⟨fun a ha => ?_, fun p hp c hc => ?_, fun p hp hS => ?_, ?_⟩
    · rw [notq a (ha q (by omega))]; exact i1 a (fun p hp => ha p (by omega))
    · by_cases hpq : p = q
      · subst hpq
        rw [hm1]
        have hph : ∀ c', phy P (D p) + c = phy P (D p) + c' → c = c' := fun c' h => by omega
        rw [if_neg (by rintro ⟨hS, h⟩; unfold phy at h; rw [if_pos hS] at h; omega)]
        interval_cases c
        · rw [if_neg (by omega), if_neg (by omega), if_pos (by simp)]; simp
        · rw [if_neg (by omega), if_pos rfl]
        · rw [if_pos rfl]
      · have hw : Wr P D p (phy P (D p) + c) := Or.inl ⟨c, hc, rfl⟩
        rw [notq _ (fun h => hpq (wr_disj P D hDlt hDinj hSB p q _ (by omega) hqK hw h))]
        exact i2 p (by omega) c hc
    · by_cases hpq : p = q
      · subst hpq
        rw [hm1, if_pos ⟨hS, rfl⟩, i4]
      · have hw : Wr P D p (P.T0 + 4 * D p + 3) := Or.inr ⟨hS, rfl⟩
        rw [notq _ (fun h => hpq (wr_disj P D hDlt hDinj hSB p q _ (by omega) hqK hw h))]
        exact i3 p (by omega) hS
    · rw [hc1, i4, h0]; rfl
end spec
end SmallX.BM
end
section
set_option autoImplicit false
namespace SmallX.BM
open OblivRAM OblivRAMLib PerfORAM SmallX.EmbedR960 OblivRAMLib2 OblivHT OblivHT2
open OblivCircuit (Circuit uprob Rec readRecs loadRecs)
variable {w : ℕ}
def mkF (v : Word w) : Bool := decide (v = Word.ofNat w 1)
noncomputable def c0R (hdist : OptShuffleAux.DistStmt) (w m₁ : ℕ) : Circ w :=
  if h : m₁ < 2 ^ w then
    Classical.choose (OptShuffleAux.intersperse_rd_of_dist hdist w 3 m₁ (by norm_num) mkF h)
  else []
theorem c0R_spec (hdist : OptShuffleAux.DistStmt) (m₁ : ℕ) (h : m₁ < 2 ^ w) :
    (c0R hdist w m₁).MaxArity 8 ∧ (c0R hdist w m₁).MaxSample (2 ^ w) ∧
      (c0R hdist w m₁).cost ≤ 2 ^ 1002 * 3 * m₁ ∧
      ∀ (dum : Rec w 3) (x y : Fin m₁ → Rec w 3),
        (∀ i, mkF (OptCompact.header (by norm_num : 0 < 3) (x i)) = false → x i = dum) →
        uprob (fun ω : {π : Equiv.Perm (Fin m₁) //
              ∀ i, mkF (OptCompact.header (by norm_num : 0 < 3) (x i)) = false → π i = i} ×
              (c0R hdist w m₁).Tape =>
            OptShuffle.output (c0R hdist w m₁) ω.2 (x ∘ ω.1.1) = y) =
          uprob (fun π : Equiv.Perm (Fin m₁) => x ∘ π = y) := by
  unfold c0R; rw [dif_pos h]
  exact Classical.choose_spec (OptShuffleAux.intersperse_rd_of_dist hdist w 3 m₁ (by norm_num) mkF h)
noncomputable def RDo (hdist : OptShuffleAux.DistStmt) {m₁ : ℕ} (t : (c0R hdist w m₁).Tape)
    (y : Fin m₁ → Elem w) : Fin m₁ → Elem w :=
  fun k => decElem (OptShuffle.output (c0R hdist w m₁) t (fun k' => encElem (y k')) k)
theorem one_ne_zero_w (hw : 1 ≤ w) : Word.ofNat w 1 ≠ Word.zero w := by
  intro h
  have := congrArg Fin.val h
  simp only [Word.ofNat, Word.zero] at this
  rw [Nat.mod_eq_of_lt (Nat.one_lt_two_pow (by omega))] at this
  exact absurd this (by norm_num)
theorem mkF_enc (hw : 1 ≤ w) (x : Elem w) :
    mkF (OptCompact.header (by norm_num : 0 < 3) (encElem x)) = false ↔ x.isSome = false := by
  rcases x with _ | ⟨k, v⟩
  · simp only [mkF, OptCompact.header, encElem, Option.isSome_none, iff_true, decide_eq_false_iff_not]
    exact decide_eq_false (fun h => one_ne_zero_w hw (Eq.symm h))
  · simp [mkF, OptCompact.header, encElem]
instance instNeTapeBM8 (c : Circ w) : Nonempty c.Tape := PerfORAM.tapeNe c
theorem rd_law (hdist : OptShuffleAux.DistStmt) (hw : 1 ≤ w) {m₁ : ℕ} (hm : m₁ < 2 ^ w)
    (x : Fin m₁ → Elem w) :
    (PMF.uniformOfFintype (PLaw2.FixT x × (c0R hdist w m₁).Tape)).map
        (fun ω : PLaw2.FixT x × (c0R hdist w m₁).Tape => RDo hdist ω.2 (x ∘ ⇑ω.1.1)) =
      (PMF.uniformOfFintype (Equiv.Perm (Fin m₁))).map (fun π : Equiv.Perm (Fin m₁) => x ∘ ⇑π) := by
  set X : Fin m₁ → Rec w 3 := fun k => encElem (x k) with hX
  let Sub := {π : Equiv.Perm (Fin m₁) //
    ∀ i, mkF (OptCompact.header (by norm_num : 0 < 3) (X i)) = false → π i = i}
  let e : PLaw2.FixT x ≃ Sub := Equiv.subtypeEquivRight fun π => forall_congr' fun k => by
    rw [show X k = encElem (x k) from rfl, mkF_enc hw]
  have : Nonempty Sub := ⟨⟨1, fun _ _ => rfl⟩⟩
  have hu := PPlace.map_of_uprob
    (fun ω : Sub × (c0R hdist w m₁).Tape => OptShuffle.output (c0R hdist w m₁) ω.2 (X ∘ ⇑ω.1.1))
    (fun π : Equiv.Perm (Fin m₁) => X ∘ ⇑π)
    (fun y => (c0R_spec hdist m₁ hm).2.2.2 (fun _ => Word.zero w) X y (fun i hi => by
      have := (mkF_enc hw (x i)).1 hi
      simp only [X]
      rcases h : x i with _ | ⟨k, v⟩
      · rfl
      · rw [h] at this; simp at this))
  have e1 : (fun ω : PLaw2.FixT x × (c0R hdist w m₁).Tape => RDo hdist ω.2 (x ∘ ⇑ω.1.1)) =
      ((fun (y : Fin m₁ → Rec w 3) k => decElem (y k)) ∘
        (fun ω : Sub × (c0R hdist w m₁).Tape => OptShuffle.output (c0R hdist w m₁) ω.2 (X ∘ ⇑ω.1.1))) ∘
        ⇑(e.prodCongr (Equiv.refl _)) := rfl
  rw [e1, PerfORAM.map_uniform_equiv, ← PMF.map_comp, hu, PMF.map_comp]
  congr 1
  funext π k
  simp only [Function.comp_apply, X]
  exact decElem_encElem hw _
noncomputable def c3C (hdist : OptShuffleAux.DistStmt) (m₁ SB Q B : ℕ) : Circ w :=
  if hd : SB + 3 * m₁ ≤ Q then PerfORAM.prune (PPlace.placeC (c0R hdist w m₁) (3 * m₁) B SB Q (Or.inl hd))
  else []
theorem c3_law (hdist : OptShuffleAux.DistStmt) (m₁ SB Q B : ℕ) (hd : SB + 3 * m₁ ≤ Q)
    (hB : (c0R hdist w m₁).cost ≤ B) (mem : Mem w)
    (hz : ∀ a, Q ≤ a → a < Q + B → mem a = Word.zero w) :
    RunD (c3C hdist m₁ SB Q B) mem =
      (PMF.uniformOfFintype (c0R hdist w m₁).Tape).map (fun t =>
        writeRecs mem SB (OptShuffle.output (c0R hdist w m₁) t (readRecs w 3 m₁ SB mem))) := by
  unfold c3C
  rw [dif_pos hd, PerfORAM.RunD_prune]
  exact PPlace.placeC_law (c0R hdist w m₁) 3 m₁ B SB Q (by norm_num) hB (Or.inl hd) mem hz
theorem readArrAt_writeRecs {m : ℕ} (mem : Mem w) (S : ℕ) (y : Fin m → Rec w 3) :
    readArrAt S m (writeRecs mem S y) = fun k => decElem (y k) := by
  funext k
  unfold readArrAt writeRecs
  congr 1
  funext c
  have hk := k.2; have hc := c.2
  rw [dif_pos ⟨by omega, by nlinarith⟩]
  have e1 : (S + 3 * k.val + c.val - S) / 3 = k.val := by omega
  have e2 : (S + 3 * k.val + c.val - S) % 3 = c.val := by omega
  simp only [e1, e2]
end SmallX.BM
end
section
set_option autoImplicit false
namespace SmallX.BM
open SmallX.PLay SmallX.PRank SmallX.PRoute SmallX.PLaw2 OblivRAMLib.CkPeel Finset OblivHT OblivHT2 OblivRAM
variable {w K j : ℕ}
def GoodE (m₁ R : ℕ) (e : Fin (2 ^ K) → Option (Bins j)) : Prop :=
  nAct (stR R e) ≤ m₁ ∧ 3 * 2 ^ j + m₁ ≤ 2 ^ K
noncomputable abbrev tgE (R : ℕ) (e : Fin (2 ^ K) → Option (Bins j)) : Fin (2 ^ K) → ℕ :=
  tgtQ (3 * 2 ^ j) (bq e) (stR R e)
theorem gm_lt {m₁ R : ℕ} {e : Fin (2 ^ K) → Option (Bins j)} (h : GoodE m₁ R e) (P' : Fin (2 ^ K) → ℕ)
    (q : Fin (2 ^ K)) : gS (stR R e) (tgE R e) P' q < 2 ^ K :=
  gS_lt _ _ _ (stR_le3 e R) (SmallX.PTgt.tgt_good R m₁ e h.1 h.2).1
    (SmallX.PTgt.tgt_good R m₁ e h.1 h.2).2.1 q
noncomputable def Gm (m₁ R : ℕ) (e : Fin (2 ^ K) → Option (Bins j)) : Equiv.Perm (Fin (2 ^ K)) := by
  classical
  exact if h : GoodE m₁ R e then
    Equiv.ofBijective (fun q => ⟨gS (stR R e) (tgE R e) (fun _ => 0) q, gm_lt h _ q⟩)
      (Finite.injective_iff_bijective.1 fun q q' hq =>
        gS_inj _ _ _ (stR_le3 e R) (SmallX.PTgt.tgt_good R m₁ e h.1 h.2).1
          (SmallX.PTgt.tgt_good R m₁ e h.1 h.2).2.1 q q' (congrArg Fin.val hq))
  else 1
theorem Gm_val {m₁ R : ℕ} {e : Fin (2 ^ K) → Option (Bins j)} (h : GoodE m₁ R e) (P' : Fin (2 ^ K) → ℕ)
    (q : Fin (2 ^ K)) : (Gm m₁ R e q).val = gS (stR R e) (tgE R e) P' q := by
  unfold Gm
  rw [dif_pos h]
  simp only [Equiv.ofBijective_apply]
  rw [gS_eq _ _ _ (stR_le3 e R), gS_eq _ _ _ (stR_le3 e R)]
theorem Gm_real {m₁ R : ℕ} {e : Fin (2 ^ K) → Option (Bins j)} (h : GoodE m₁ R e) (q : Fin (2 ^ K))
    (hq : stR R e q ≠ 0) : (Gm m₁ R e q).val = tgE R e q := by
  rw [Gm_val h (fun _ => 0), gS_eq _ _ _ (stR_le3 e R), if_neg hq]
theorem Gm_inv {m₁ R : ℕ} {e : Fin (2 ^ K) → Option (Bins j)} (h : GoodE m₁ R e) (x : Fin (2 ^ K)) :
    stR R e ((Gm m₁ R e).symm x) = 0 ∨
    (stR R e ((Gm m₁ R e).symm x) = 1 ∧ ∃ hk : x.val - 3 * 2 ^ j < m₁, 3 * 2 ^ j ≤ x.val ∧
      stsG (m₁ := m₁) R e ⟨_, hk⟩ = some ((Gm m₁ R e).symm x)) ∨
    ((stR R e ((Gm m₁ R e).symm x) = 2 ∨ stR R e ((Gm m₁ R e).symm x) = 3) ∧
      ∃ ht : x.val < 3 * 2 ^ j, tabG R e ⟨_, ht⟩ = some ((Gm m₁ R e).symm x)) := by
  set q := (Gm m₁ R e).symm x
  have hx : x.val = (Gm m₁ R e q).val := by simp [q]
  have hg := SmallX.PTgt.tgt_good R m₁ e h.1 h.2
  have hle := stR_le3 e R q
  rcases (show stR R e q = 0 ∨ stR R e q = 1 ∨ stR R e q = 2 ∨ stR R e q = 3 by omega) with h0 | h1 | h2
  · exact Or.inl h0
  · right; left
    obtain ⟨hk, hS, hs⟩ := hg.2.2.2 q h1
    have e1 : x.val = tgE R e q := by rw [hx, Gm_real h q (by omega)]
    refine ⟨h1, by rw [e1]; exact hk, by rw [e1]; exact hS, ?_⟩
    convert hs using 3
    rw [e1]
  · right; right
    obtain ⟨ht, hs⟩ := hg.2.2.1 q (by omega)
    have e1 : x.val = tgE R e q := by rw [hx, Gm_real h q (by omega)]
    refine ⟨by omega, by rw [e1]; exact ht, ?_⟩
    convert hs using 3
theorem tabG_of_Gm {m₁ R : ℕ} {e : Fin (2 ^ K) → Option (Bins j)} (h : GoodE m₁ R e)
    (t : Fin (3 * 2 ^ j)) (q' : Fin (2 ^ K)) (hq' : tabG R e t = some q') :
    (Gm m₁ R e q').val = t.val ∧ (stR R e q' = 2 ∨ stR R e q' = 3) := by
  classical
  have hg := SmallX.PTgt.tgt_good R m₁ e h.1 h.2
  have hp := pick_spec _ q' hq'
  have hheld : stR R e q' = 2 ∨ stR R e q' = 3 := by
    rcases hp.1 with ⟨h2, -⟩ | ⟨h3, -⟩
    · exact Or.inl h2
    · exact Or.inr h3
  obtain ⟨ht, hs⟩ := hg.2.2.1 q' hheld
  have := (tabG_ok (m₁ := m₁) R e h.1).1 _ _ q' hs hq'
  refine ⟨?_, hheld⟩
  rw [Gm_real h q' (by omega)]
  exact congrArg Fin.val this
theorem stsG_of_Gm {m₁ R : ℕ} {e : Fin (2 ^ K) → Option (Bins j)} (h : GoodE m₁ R e)
    (k : Fin m₁) (q' : Fin (2 ^ K)) (hq' : stsG (m₁ := m₁) R e k = some q') :
    (Gm m₁ R e q').val = 3 * 2 ^ j + k.val ∧ stR R e q' = 1 := by
  classical
  have hg := SmallX.PTgt.tgt_good R m₁ e h.1 h.2
  have hp := pick_spec _ q' hq'
  obtain ⟨hk, hS, hs⟩ := hg.2.2.2 q' hp.1
  have := (tabG_ok (m₁ := m₁) R e h.1).2.1 _ _ q' hs hq'
  have hv : tgtQ (3 * 2 ^ j) (bq e) (stR R e) q' - 3 * 2 ^ j = k.val := by
    have := congrArg Fin.val this; simpa using this
  refine ⟨?_, hp.1⟩
  rw [Gm_real h q' (by omega)]
  show tgtQ (3 * 2 ^ j) (bq e) (stR R e) q' = _
  omega
section land
variable {n : ℕ} (I : Fin n → Elem w) (F : Word w → Bins j) (m₁ R : ℕ)
  (P : Fin n ↪ Fin (2 ^ K)) (ψ : Equiv.Perm (Fin (2 ^ K)))
theorem Zof_psi (q : Fin (2 ^ K)) :
    Zof I P (ψ q) = (Qinv (P.trans ψ.symm.toEmbedding) q).bind I := by
  unfold Zof; rw [Qinv_trans]
theorem bind_dummy (Q : Fin n ↪ Fin (2 ^ K)) (q : Fin (2 ^ K))
    (h0 : stR R (seqQ (SmallX.hvec F I) Q) q = 0) : (Qinv Q q).bind I = none := by
  have := (stR_zero (seqQ (SmallX.hvec F I) Q) R q).1 h0
  unfold seqQ at this
  rcases hq : Qinv Q q with _ | i
  · rfl
  · rw [hq] at this
    simp only [Option.bind_some, SmallX.hvec, Option.isSome_map] at this
    simp only [Option.bind_some]
    rcases hI : I i with _ | x
    · rfl
    · rw [hI] at this; simp at this
variable (hm : nAct (stR R (seqQ (SmallX.hvec F I) (P.trans ψ.symm.toEmbedding))) ≤ m₁)
  (hK : 3 * 2 ^ j + m₁ ≤ 2 ^ K)
include hm hK
theorem slot_tab (t : Fin (3 * 2 ^ j)) :
    Zof I P (ψ ((Gm m₁ R (eOf F (Zof I P) ψ)).symm ⟨t.val, by have := t.2; omega⟩)) =
      (layB m₁ R (SmallX.hvec F I) (P.trans ψ.symm.toEmbedding) t).bind I := by
  set Q := P.trans ψ.symm.toEmbedding
  set e := seqQ (SmallX.hvec F I) Q
  have he : eOf F (Zof I P) ψ = e := eOf_Zof F I P ψ
  have hG : GoodE m₁ R e := ⟨hm, hK⟩
  rw [he, Zof_psi]
  set x : Fin (2 ^ K) := ⟨t.val, by have := t.2; omega⟩
  have hlay : layB m₁ R (SmallX.hvec F I) Q t = (tabG R e t).bind (Qinv Q) := by
    unfold layB tabQ; rw [if_pos hm]
  rw [hlay]
  rcases Gm_inv hG x with h0 | ⟨h1, hk, hS, -⟩ | ⟨-, ht, hs⟩
  · rw [bind_dummy I F R Q _ h0]
    rcases htab : tabG R e t with _ | q'
    · rfl
    · exfalso
      obtain ⟨hv, hst⟩ := tabG_of_Gm hG t q' htab
      have : q' = (Gm m₁ R e).symm x := by
        rw [Equiv.eq_symm_apply]; exact Fin.ext hv
      rw [← this] at h0; omega
  · exfalso; have := t.2; simp [x] at hS; omega
  · have e1 : (⟨x.val, ht⟩ : Fin (3 * 2 ^ j)) = t := Fin.ext rfl
    rw [e1] at hs; rw [hs]; rfl
theorem slot_sts (k : Fin m₁) :
    Zof I P (ψ ((Gm m₁ R (eOf F (Zof I P) ψ)).symm ⟨3 * 2 ^ j + k.val, by have := k.2; omega⟩)) =
      placeArr I (stpB m₁ R (SmallX.hvec F I) (P.trans ψ.symm.toEmbedding)) k := by
  set Q := P.trans ψ.symm.toEmbedding
  set e := seqQ (SmallX.hvec F I) Q
  have he : eOf F (Zof I P) ψ = e := eOf_Zof F I P ψ
  have hG : GoodE m₁ R e := ⟨hm, hK⟩
  rw [he, Zof_psi]
  set x : Fin (2 ^ K) := ⟨3 * 2 ^ j + k.val, by have := k.2; omega⟩
  have hsts : stpB m₁ R (SmallX.hvec F I) Q k = (stsG R e k).bind (Qinv Q) := by
    unfold stpB stsQ; rw [if_pos hm]
  have hpl : placeArr I (stpB m₁ R (SmallX.hvec F I) Q) k = (stpB m₁ R (SmallX.hvec F I) Q k).bind I := by
    unfold placeArr; rcases stpB m₁ R (SmallX.hvec F I) Q k with _ | i <;> rfl
  rw [hpl, hsts]
  rcases Gm_inv hG x with h0 | ⟨-, hk, -, hs⟩ | ⟨-, ht, -⟩
  · rw [bind_dummy I F R Q _ h0]
    rcases hst : stsG (m₁ := m₁) R e k with _ | q'
    · rfl
    · exfalso
      obtain ⟨hv, hst1⟩ := stsG_of_Gm hG k q' hst
      have : q' = (Gm m₁ R e).symm x := by
        rw [Equiv.eq_symm_apply]; exact Fin.ext hv
      rw [← this] at h0; omega
  · have e1 : (⟨x.val - 3 * 2 ^ j, hk⟩ : Fin m₁) = k := Fin.ext (by simp [x])
    rw [e1] at hs; rw [hs]; rfl
  · exfalso; simp [x] at ht
end land
end SmallX.BM
end
section
set_option autoImplicit false
namespace SmallX.BM
open OblivRAM OblivRAMLib PerfORAM SmallX.EmbedR960 OblivRAMLib2 OblivHT OblivHT2
open OblivCircuit (Circuit uprob Rec readRecs loadRecs)
variable {w : ℕ}
noncomputable def mkBP (hdist : OptShuffleAux.DistStmt) (n m₁ R K j z β BW : ℕ) : BP w :=
  let S0 := 3 * 2 ^ j
  let SB := 3 * n
  let T0 := SB + 3 * (2 ^ K - S0)
  let Zb := T0 + 4 * (S0 + 3)
  let Hb := Zb + 3 * 2 ^ K + 1
  let QW := Hb + 2 ^ (K + 1)
  { K := K, j := j, z := z, β := β, Zb := Zb, Hb := Hb, T0 := T0, S0 := S0, SB := SB
    c1 := c1C hdist n K Zb QW BW
    c2 := c2C z β K (Hb - 1) Hb R S0
    c3 := c3C hdist m₁ SB QW BW }
def qwOf (P : BP w) : ℕ := P.Hb + 2 ^ (P.K + 1)
theorem xJ_block {n M : ℕ} (J : Fin n → Elem w) (π : Equiv.Perm (Fin n)) (ρ : Equiv.Perm (Fin M)) :
    xJ (n + M) (J ∘ ⇑π) = xJ (n + M) J ∘ ⇑(OptShuffle.blockPerm π ρ) := by
  funext i
  refine Fin.addCases (fun i => ?_) (fun i => ?_) i
  · rw [Function.comp_apply, OptShuffleAux.blockPerm_castAdd]
    simp [xJ, Fin.castAdd]
  · rw [Function.comp_apply, OptShuffleAux.blockPerm_natAdd]
    simp [xJ, Fin.natAdd]
theorem xJ_enc {n : ℕ} (N : ℕ) (J : Fin n → Elem w) (i : Fin N) :
    ∃ x : Elem w, xJ N J i = encElem x := by
  unfold xJ
  split_ifs with h
  · exact ⟨_, rfl⟩
  · exact ⟨none, rfl⟩
theorem c0I_range (hdist : OptShuffleAux.DistStmt) {n : ℕ} (K : ℕ) (hNw : n + (2 ^ K - n) < 2 ^ w)
    (I : Fin n → Elem w) (π : Equiv.Perm (Fin n)) (ρ : Equiv.Perm (Fin (2 ^ K - n)))
    (t : (c0I hdist w n K).Tape) :
    ∃ π' : Equiv.Perm (Fin (n + (2 ^ K - n))), xJ (n + (2 ^ K - n)) I ∘ ⇑π' =
      OptShuffle.output (c0I hdist w n K) t (xJ (n + (2 ^ K - n)) I ∘ ⇑(OptShuffle.blockPerm π ρ)) := by
  have hu := PPlace.map_of_uprob
    (fun ω : Equiv.Perm (Fin n) × Equiv.Perm (Fin (2 ^ K - n)) × (c0I hdist w n K).Tape =>
      OptShuffle.output (c0I hdist w n K) ω.2.2 (xJ (n + (2 ^ K - n)) I ∘ OptShuffle.blockPerm ω.1 ω.2.1))
    (fun π : Equiv.Perm (Fin (n + (2 ^ K - n))) => xJ (n + (2 ^ K - n)) I ∘ ⇑π)
    (fun y => (c0I_spec hdist n K hNw).2.2.2 _ y)
  exact PLaw2.range_of_map_eq _ _ hu (π, ρ, t)
noncomputable def m1Of (hdist : OptShuffleAux.DistStmt) {n : ℕ} (K Zb : ℕ) (J : Fin n → Elem w)
    (t : (c0I hdist w n K).Tape) : Mem w :=
  writeRecs (cpM Zb J) Zb (OptShuffle.output (c0I hdist w n K) t (xJ (n + (2 ^ K - n)) J))
theorem z_canon (hdist : OptShuffleAux.DistStmt) (hw : 1 ≤ w) {n : ℕ} (K Zb : ℕ)
    (hN : n + (2 ^ K - n) = 2 ^ K) (hNw : n + (2 ^ K - n) < 2 ^ w)
    (I : Fin n → Elem w) (π : Equiv.Perm (Fin n)) (ρ : Equiv.Perm (Fin (2 ^ K - n)))
    (t : (c0I hdist w n K).Tape) (p : Fin (2 ^ K)) (c : Fin 3) :
    m1Of hdist K Zb (I ∘ ⇑π) t (Zb + 3 * p.val + c.val) = encElem (Zout hdist K I hN (π, ρ, t) p) c := by
  obtain ⟨π', hπ'⟩ := c0I_range hdist K hNw I π ρ t
  have e1 := writeRecs_apply_in (cpM Zb (I ∘ ⇑π)) Zb
    (OptShuffle.output (c0I hdist w n K) t (xJ (n + (2 ^ K - n)) (I ∘ ⇑π))) (Fin.cast hN.symm p) c
  simp only [Fin.val_cast] at e1
  unfold m1Of
  rw [e1]
  unfold Zout
  simp only
  rw [← xJ_block I π ρ, ← hπ'] at *
  obtain ⟨x, hx⟩ := xJ_enc (n + (2 ^ K - n)) I (π' (Fin.cast hN.symm p))
  simp only [Function.comp_apply, hx, decElem_encElem hw]
theorem runD_untouched {W : Type} : ∀ (c : Circuit W) (mem : ℕ → W) (a : ℕ),
    (∀ g ∈ c, ∀ i, g.addr i ≠ a) → OptCompactLib.runD c mem a = mem a
  | [], _, _, _ => rfl
  | g :: c, mem, a, ha => by
      show OptCompactLib.runD c (g.apply mem ⟨0, g.m_pos⟩) a = _
      rw [runD_untouched c _ a (fun g' hg' => ha g' (by simp [hg'])),
        PerfORAM.Circ.gate_apply_of_not_mem g mem _ a (ha g (by simp))]
theorem m2F_frame (P : BP w) (O : Oracle w) (m : Mem w) (R S0 : ℕ) (ψ : Equiv.Perm (Fin (2 ^ P.K)))
    (hH : 0 < P.Hb) (hβK : P.β ≤ P.K + 1) (a : ℕ) (ha : a < P.Hb - 1 ∨ P.Hb + 2 ^ (P.K + 1) ≤ a) :
    m2F P O m R S0 ψ a = m a := by
  unfold m2F gCx
  rw [dif_pos (by omega : P.Hb - 1 < P.Hb)]
  have hres := SmallX.PGCost.gC_res (w := w) P.z P.β P.K P.Hb (P.Hb - 1) (hsc_of (show P.Hb - 1 < P.Hb by omega)) hβK R S0
  rw [runD_untouched _ _ a (fun g hg i => by
    rcases hres.2.2.1 g hg i with h | ⟨u, hu, h⟩
    · rw [h]; have := Nat.two_pow_pos (P.K + 1); omega
    · rw [h]
      have : u < 2 ^ (P.K + 1) := lt_of_le_of_lt (Nat.le_mul_of_pos_right u (Nat.two_pow_pos _)) hu
      omega)]
  unfold wrR
  rw [SmallX.PORP.wrF_out]
  intro ⟨h1, h2⟩
  rcases ha with ha | ha
  · omega
  · have : a - P.Hb < 2 ^ (P.K + 1) :=
      lt_of_le_of_lt (Nat.le_mul_of_pos_right _ (Nat.two_pow_pos _)) h2
    omega
end SmallX.BM
end
section
set_option autoImplicit false
namespace SmallX.BM
open OblivRAM OblivRAMLib PerfORAM SmallX.EmbedR960 OblivRAMLib2 OblivHT OblivHT2
open SmallX.PLay SmallX.PLaw2
open OblivCircuit (Circuit uprob Rec readRecs loadRecs)
variable {w : ℕ}
structure BLay (P : BP w) (n m₁ : ℕ) : Prop where
  hS0 : P.S0 = 3 * 2 ^ P.j
  hSB : P.SB = 3 * n
  hT0 : P.T0 = P.SB + 3 * (2 ^ P.K - P.S0)
  hZb : P.Zb = P.T0 + 4 * (P.S0 + 3)
  hHb : P.Hb = P.Zb + 3 * 2 ^ P.K + 1
  hjK : 3 * 2 ^ P.j + m₁ ≤ 2 ^ P.K
  hnK : n ≤ 2 ^ P.K
theorem mkBP_lay (hdist : OptShuffleAux.DistStmt) (n m₁ R K j z β BW : ℕ)
    (hjK : 3 * 2 ^ j + m₁ ≤ 2 ^ K) (hnK : n ≤ 2 ^ K) :
    BLay (mkBP (w := w) hdist n m₁ R K j z β BW) n m₁ :=
  ⟨rfl, rfl, rfl, rfl, rfl, hjK, hnK⟩
def natF {N : ℕ} (D : Equiv.Perm (Fin N)) (p : ℕ) : ℕ := if h : p < N then (D ⟨p, h⟩).val else 0
theorem natF_lt {N : ℕ} (D : Equiv.Perm (Fin N)) (p : ℕ) (hp : p < N) : natF D p < N := by
  unfold natF; rw [dif_pos hp]; exact (D _).2
theorem natF_inj {N : ℕ} (D : Equiv.Perm (Fin N)) (p p' : ℕ) (hp : p < N) (hp' : p' < N)
    (h : natF D p = natF D p') : p = p' := by
  unfold natF at h; rw [dif_pos hp, dif_pos hp'] at h
  have := D.injective (Fin.ext h)
  simpa using this
section st
variable (hdist : OptShuffleAux.DistStmt) (P : BP w) {n : ℕ} (m₁ R : ℕ) (hL : BLay P n m₁)
  (O : Oracle w) (I : Fin n → Elem w)
theorem hN_of (hL : BLay P n m₁) : n + (2 ^ P.K - n) = 2 ^ P.K := by have := hL.hnK; omega
noncomputable def eW (hN : n + (2 ^ P.K - n) = 2 ^ P.K)
    (ω : Equiv.Perm (Fin n) × Equiv.Perm (Fin (2 ^ P.K - n)) × (c0I hdist w n P.K).Tape)
    (ψ : Equiv.Perm (Fin (2 ^ P.K))) : Fin (2 ^ P.K) → Option (Bins P.j) :=
  eOf (TwoChoice.hsh P.j O) (Zout hdist P.K I hN ω) ψ
noncomputable def Dp (hN : n + (2 ^ P.K - n) = 2 ^ P.K)
    (ω : Equiv.Perm (Fin n) × Equiv.Perm (Fin (2 ^ P.K - n)) × (c0I hdist w n P.K).Tape)
    (ψ : Equiv.Perm (Fin (2 ^ P.K))) : Equiv.Perm (Fin (2 ^ P.K)) :=
  Gm m₁ R (eW hdist P O I hN ω ψ) * ψ⁻¹
noncomputable def m3Of (m1 : Mem w) (ψ : Equiv.Perm (Fin (2 ^ P.K))) : Mem w :=
  (rSt P (m2F P O m1 R (3 * 2 ^ P.j) ψ) (2 ^ P.K)).1
variable (hw : 1 ≤ w) (hKw : P.K < w)
include hL hw hKw
theorem hNw_of : n + (2 ^ P.K - n) < 2 ^ w := by
  rw [hN_of P m₁ hL]; exact Nat.pow_lt_pow_right (by norm_num) hKw
theorem zm_eq (π : Equiv.Perm (Fin n)) (ρ : Equiv.Perm (Fin (2 ^ P.K - n))) (t1 : (c0I hdist w n P.K).Tape) :
    BM.Zm P (m1Of hdist P.K P.Zb (I ∘ ⇑π) t1) = Zout hdist P.K I (hN_of P m₁ hL) (π, ρ, t1) := by
  funext p
  unfold BM.Zm
  have : (fun c : Fin 3 => m1Of hdist P.K P.Zb (I ∘ ⇑π) t1 (P.Zb + 3 * p.val + c.val)) =
      encElem (Zout hdist P.K I (hN_of P m₁ hL) (π, ρ, t1) p) := by
    funext c
    exact z_canon hdist hw P.K P.Zb (hN_of P m₁ hL) (hNw_of P m₁ hL hw hKw) I π ρ t1 p c
  rw [this, decElem_encElem hw]
omit hw hKw in
theorem m1_low (J : Fin n → Elem w) (t1 : (c0I hdist w n P.K).Tape) (a : ℕ)
    (ha : 3 * n ≤ a) (ha2 : a < P.Zb ∨ P.Zb + 3 * 2 ^ P.K ≤ a) :
    m1Of hdist P.K P.Zb J t1 a = Word.zero w := by
  have hN := hN_of P m₁ hL
  unfold m1Of
  rw [writeRecs_apply_out _ _ _ _ (by rw [hN]; omega)]
  unfold cpM
  rw [if_neg (by have := hL.hSB; have := hL.hT0; have := hL.hZb; omega)]
  exact loadArr_out J a ha
theorem eW_good (hmQ : ∀ Q : Fin n ↪ Fin (2 ^ P.K),
      OblivRAMLib.CkPeel.nAct (stR R (seqQ (SmallX.hvec (TwoChoice.hsh P.j O) I) Q)) ≤ m₁)
    (ω : Equiv.Perm (Fin n) × Equiv.Perm (Fin (2 ^ P.K - n)) × (c0I hdist w n P.K).Tape)
    (ψ : Equiv.Perm (Fin (2 ^ P.K))) :
    ∃ P' : Fin n ↪ Fin (2 ^ P.K), Zout hdist P.K I (hN_of P m₁ hL) ω = Zof I P' ∧
      GoodE m₁ R (eW hdist P O I (hN_of P m₁ hL) ω ψ) := by
  obtain ⟨ρ', hρ'⟩ := range_of_map_eq _ _
    (zout_law hdist hw P.K I (hN_of P m₁ hL) (hNw_of P m₁ hL hw hKw)) ω
  refine ⟨PLaw1.embOf hL.hnK ρ', by rw [← hρ', X0_embOf I hL.hnK], ?_⟩
  unfold eW
  rw [← hρ', X0_embOf I hL.hnK, eOf_Zof]
  exact ⟨hmQ _, hL.hjK⟩
variable (hβ1 : 1 ≤ P.β) (hβK : P.β ≤ P.K + 1) (hbw : P.z * 8 * 2 ^ P.β ≤ w)
  (hKz : 2 ^ (P.K + 1) < 2 ^ P.z) (hZ8 : 8 ≤ 2 ^ P.z) (hjz : P.j ≤ P.z)
  (hmQ : ∀ Q : Fin n ↪ Fin (2 ^ P.K),
      OblivRAMLib.CkPeel.nAct (stR R (seqQ (SmallX.hvec (TwoChoice.hsh P.j O) I) Q)) ≤ m₁)
include hβ1 hβK hbw hKz hZ8 hjz hmQ
omit hw hKw hβ1 hβK hbw hKz hZ8 hjz hmQ in
theorem hH_pos : 0 < P.Hb := by have := hL.hHb; omega
theorem dOf_eq (π : Equiv.Perm (Fin n)) (ρ : Equiv.Perm (Fin (2 ^ P.K - n)))
    (t1 : (c0I hdist w n P.K).Tape) (ψ : Equiv.Perm (Fin (2 ^ P.K))) (p : Fin (2 ^ P.K)) :
    dOf P (m2F P O (m1Of hdist P.K P.Zb (I ∘ ⇑π) t1) R (3 * 2 ^ P.j) ψ) p.val =
      (Dp hdist P m₁ R O I (hN_of P m₁ hL) (π, ρ, t1) ψ p).val := by
  obtain ⟨-, -, hG⟩ := eW_good hdist P m₁ R hL O I hw hKw hmQ (π, ρ, t1) ψ
  have hsc : m1Of hdist P.K P.Zb (I ∘ ⇑π) t1 (P.Hb - 1) = Word.zero w :=
    m1_low hdist P m₁ hL (I ∘ ⇑π) t1 _ (by
      have := hL.hHb; have := hL.hZb; have := hL.hT0; have := hL.hSB; omega)
      (Or.inr (by have := hL.hHb; omega))
  have hz := zm_eq hdist P m₁ hL I hw hKw π ρ t1
  have hm : OblivRAMLib.CkPeel.nAct (stR R (eOf (TwoChoice.hsh P.j O)
      (BM.Zm P (m1Of hdist P.K P.Zb (I ∘ ⇑π) t1)) ψ)) ≤ m₁ := by rw [hz]; exact hG.1
  rw [dOf_m2 P O _ R m₁ ψ (hH_pos P m₁ hL) hβ1 hβK hbw hKz hZ8 hjz hsc hm hL.hjK p]
  unfold Dp
  rw [Equiv.Perm.mul_apply, Gm_val hG (fun q => (ψ q).val)]
  unfold eW
  rw [hz]
  rfl
theorem m3_spec (π : Equiv.Perm (Fin n)) (ρ : Equiv.Perm (Fin (2 ^ P.K - n)))
    (t1 : (c0I hdist w n P.K).Tape) (ψ : Equiv.Perm (Fin (2 ^ P.K))) :
    (∀ a, (∀ p, p < 2 ^ P.K → ¬ Wr P (natF (Dp hdist P m₁ R O I (hN_of P m₁ hL) (π, ρ, t1) ψ)) p a) →
      m3Of P R O (m1Of hdist P.K P.Zb (I ∘ ⇑π) t1) ψ a =
        m2F P O (m1Of hdist P.K P.Zb (I ∘ ⇑π) t1) R (3 * 2 ^ P.j) ψ a) ∧
    (∀ p, p < 2 ^ P.K → ∀ c, c < 3 →
      m3Of P R O (m1Of hdist P.K P.Zb (I ∘ ⇑π) t1) ψ
          (phy P (natF (Dp hdist P m₁ R O I (hN_of P m₁ hL) (π, ρ, t1) ψ) p) + c) =
        m2F P O (m1Of hdist P.K P.Zb (I ∘ ⇑π) t1) R (3 * 2 ^ P.j) ψ (P.Zb + 3 * p + c)) ∧
    (∀ p, p < 2 ^ P.K → natF (Dp hdist P m₁ R O I (hN_of P m₁ hL) (π, ρ, t1) ψ) p < P.S0 →
      m3Of P R O (m1Of hdist P.K P.Zb (I ∘ ⇑π) t1) ψ
          (P.T0 + 4 * natF (Dp hdist P m₁ R O I (hN_of P m₁ hL) (π, ρ, t1) ψ) p + 3) =
        wd w (cntF P (m2F P O (m1Of hdist P.K P.Zb (I ∘ ⇑π) t1) R (3 * 2 ^ P.j) ψ) p)) := by
  set D := Dp hdist P m₁ R O I (hN_of P m₁ hL) (π, ρ, t1) ψ
  have h := rSt_spec P (m2F P O (m1Of hdist P.K P.Zb (I ∘ ⇑π) t1) R (3 * 2 ^ P.j) ψ) (natF D)
    (fun p hp => natF_lt D p hp) (fun p p' hp hp' he => natF_inj D p p' hp hp' he)
    (by have := hL.hT0; omega) (by have := hL.hZb; omega) (by have := hL.hHb; omega)
    (fun p hp => by
      rw [dOf_eq hdist P m₁ R hL O I hw hKw hβ1 hβK hbw hKz hZ8 hjz hmQ π ρ t1 ψ ⟨p, hp⟩]
      unfold natF; rw [dif_pos hp]) (2 ^ P.K) le_rfl
  exact ⟨h.1, h.2.1, h.2.2.1⟩
theorem m3_low (π : Equiv.Perm (Fin n)) (ρ : Equiv.Perm (Fin (2 ^ P.K - n)))
    (t1 : (c0I hdist w n P.K).Tape) (ψ : Equiv.Perm (Fin (2 ^ P.K))) (a : ℕ)
    (ha : a < P.SB ∨ (P.T0 + 4 * P.S0 ≤ a ∧ a < P.Hb - 1) ∨ P.Hb + 2 ^ (P.K + 1) ≤ a) :
    m3Of P R O (m1Of hdist P.K P.Zb (I ∘ ⇑π) t1) ψ a = m1Of hdist P.K P.Zb (I ∘ ⇑π) t1 a := by
  set D := Dp hdist P m₁ R O I (hN_of P m₁ hL) (π, ρ, t1) ψ
  rw [(m3_spec hdist P m₁ R hL O I hw hKw hβ1 hβK hbw hKz hZ8 hjz hmQ π ρ t1 ψ).1 a (fun p hp hW => by
    have := wr_range P (natF D) (fun p hp => natF_lt D p hp) (by have := hL.hT0; omega) p a hp hW
    have := hL.hHb; have := hL.hZb; omega)]
  exact m2F_frame P O _ R _ ψ (hH_pos P m₁ hL) hβK a (by
    rcases ha with h | h | h
    · left; have := hL.hHb; have := hL.hZb; have := hL.hT0; omega
    · left; omega
    · right; exact h)
theorem Dp_symm (ω : Equiv.Perm (Fin n) × Equiv.Perm (Fin (2 ^ P.K - n)) × (c0I hdist w n P.K).Tape)
    (ψ : Equiv.Perm (Fin (2 ^ P.K))) (x : Fin (2 ^ P.K)) :
    (Dp hdist P m₁ R O I (hN_of P m₁ hL) ω ψ).symm x =
      ψ ((Gm m₁ R (eW hdist P O I (hN_of P m₁ hL) ω ψ)).symm x) := by
  rw [Equiv.symm_apply_eq]
  unfold Dp
  rw [Equiv.Perm.mul_apply]
  simp
theorem m3_rec (π : Equiv.Perm (Fin n)) (ρ : Equiv.Perm (Fin (2 ^ P.K - n)))
    (t1 : (c0I hdist w n P.K).Tape) (ψ : Equiv.Perm (Fin (2 ^ P.K))) (x : Fin (2 ^ P.K)) (c : Fin 3) :
    m3Of P R O (m1Of hdist P.K P.Zb (I ∘ ⇑π) t1) ψ (phy P x.val + c.val) =
      encElem (Zout hdist P.K I (hN_of P m₁ hL) (π, ρ, t1)
        (ψ ((Gm m₁ R (eW hdist P O I (hN_of P m₁ hL) (π, ρ, t1) ψ)).symm x))) c := by
  set D := Dp hdist P m₁ R O I (hN_of P m₁ hL) (π, ρ, t1) ψ
  set p := D.symm x
  have hp : natF D p.val = x.val := by
    unfold natF; rw [dif_pos p.2]; simp [p]
  have h := (m3_spec hdist P m₁ R hL O I hw hKw hβ1 hβK hbw hKz hZ8 hjz hmQ π ρ t1 ψ).2.1 p.val p.2
    c.val c.2
  rw [hp] at h
  rw [h, m2F_frame P O _ R _ ψ (hH_pos P m₁ hL) hβK _ (Or.inl (by
    have := p.2; have := c.2; have := hL.hHb; omega)),
    z_canon hdist hw P.K P.Zb (hN_of P m₁ hL) (hNw_of P m₁ hL hw hKw) I π ρ t1 p c]
  rw [← Dp_symm hdist P m₁ R hL O I hw hKw hβ1 hβK hbw hKz hZ8 hjz hmQ]
end st
end SmallX.BM
end
section
set_option autoImplicit false
namespace SmallX.BM
open OblivRAM OblivRAMLib PerfORAM SmallX.EmbedR960 OblivRAMLib2 OblivHT OblivHT2
open SmallX.PLay SmallX.PLaw2
open OblivCircuit (Circuit uprob Rec readRecs loadRecs)
variable {w : ℕ}
def rTrD (P : BP w) (p d : ℕ) : Trace :=
  [(false, P.Hb + p / 2 ^ P.β), (false, P.Zb + 3 * p), (false, P.Zb + 3 * p + 1),
    (false, P.Zb + 3 * p + 2), (true, phy P d), (true, phy P d + 1),
    (true, phy P d + 2)] ++
    (if d < P.S0 then [(true, P.T0 + 4 * d + 3)] else [])
def routeTrD (P : BP w) (d : ℕ → ℕ) (q : ℕ) : Trace := (List.range q).flatMap (fun p => rTrD P p (d p))
noncomputable def TRd (P : BP w) (D : Equiv.Perm (Fin (2 ^ P.K))) : Trace :=
  circTrace P.c1 ++ (hashTr P (2 ^ P.K) ++ (circTrace P.c2 ++ (routeTrD P (natF D) (2 ^ P.K) ++
    circTrace P.c3)))
noncomputable def preZ (P : BP w) (m₁ R : ℕ) (F : Word w → Bins P.j) (Z : Fin (2 ^ P.K) → Elem w)
    (ψ : Equiv.Perm (Fin (2 ^ P.K))) : Fin m₁ → Elem w :=
  fun k => if h : 3 * 2 ^ P.j + k.val < 2 ^ P.K then
    Z (ψ ((Gm m₁ R (eOf F Z ψ)).symm ⟨3 * 2 ^ P.j + k.val, h⟩)) else none
noncomputable def m4Of (hdist : OptShuffleAux.DistStmt) (P : BP w) (m₁ R : ℕ) (O : Oracle w)
    (m1 : Mem w) (ψ : Equiv.Perm (Fin (2 ^ P.K))) (t3 : (c0R hdist w m₁).Tape) : Mem w :=
  writeRecs (m3Of P R O m1 ψ) P.SB
    (OptShuffle.output (c0R hdist w m₁) t3 (readRecs w 3 m₁ P.SB (m3Of P R O m1 ψ)))
theorem flatMap_range_congr {α : Type} (f g : ℕ → List α) :
    ∀ q, (∀ p, p < q → f p = g p) → (List.range q).flatMap f = (List.range q).flatMap g
  | 0, _ => rfl
  | q + 1, h => by
    rw [List.range_succ, List.flatMap_append, List.flatMap_append,
      flatMap_range_congr f g q (fun p hp => h p (by omega))]
    simp [h q (by omega)]
noncomputable def TRm (P : BP w) (O : Oracle w) (R : ℕ) (m1 : Mem w) (ψ : Equiv.Perm (Fin (2 ^ P.K))) :
    Trace :=
  circTrace P.c1 ++ (hashTr P (2 ^ P.K) ++ (circTrace P.c2 ++
    (routeTr P (m2F P O m1 R (3 * 2 ^ P.j) ψ) (2 ^ P.K) ++ circTrace P.c3)))
section st
variable (hdist : OptShuffleAux.DistStmt) (P : BP w) {n : ℕ} (m₁ R : ℕ) (hL : BLay P n m₁)
  (O : Oracle w) (I : Fin n → Elem w)
include hL in
theorem hpre_eq (hmQ : ∀ Q : Fin n ↪ Fin (2 ^ P.K),
      OblivRAMLib.CkPeel.nAct (stR R (seqQ (SmallX.hvec (TwoChoice.hsh P.j O) I) Q)) ≤ m₁)
    (P' : Fin n ↪ Fin (2 ^ P.K)) (ψ : Equiv.Perm (Fin (2 ^ P.K))) :
    preZ P m₁ R (TwoChoice.hsh P.j O) (Zof I P') ψ =
      placeArr I (stpB m₁ R (SmallX.hvec (TwoChoice.hsh P.j O) I) (P'.trans ψ.symm.toEmbedding)) := by
  funext k
  unfold preZ
  rw [dif_pos (by have := k.2; have := hL.hjK; omega)]
  exact slot_sts I (TwoChoice.hsh P.j O) m₁ R P' ψ (hmQ _) hL.hjK k
variable (hw : 1 ≤ w) (hKw : P.K < w)
  (hβ1 : 1 ≤ P.β) (hβK : P.β ≤ P.K + 1) (hbw : P.z * 8 * 2 ^ P.β ≤ w)
  (hKz : 2 ^ (P.K + 1) < 2 ^ P.z) (hZ8 : 8 ≤ 2 ^ P.z) (hjz : P.j ≤ P.z)
  (hmQ : ∀ Q : Fin n ↪ Fin (2 ^ P.K),
      OblivRAMLib.CkPeel.nAct (stR R (seqQ (SmallX.hvec (TwoChoice.hsh P.j O) I) Q)) ≤ m₁)
include hL hw hKw hβ1 hβK hbw hKz hZ8 hjz hmQ
theorem hst_eq (π : Equiv.Perm (Fin n)) (ρ : Equiv.Perm (Fin (2 ^ P.K - n)))
    (t1 : (c0I hdist w n P.K).Tape) (ψ : Equiv.Perm (Fin (2 ^ P.K))) (t3 : (c0R hdist w m₁).Tape) :
    readArrAt (3 * n) m₁ (m4Of hdist P m₁ R O (m1Of hdist P.K P.Zb (I ∘ ⇑π) t1) ψ t3) =
      RDo hdist t3 (preZ P m₁ R (TwoChoice.hsh P.j O) (Zout hdist P.K I (hN_of P m₁ hL) (π, ρ, t1)) ψ) := by
  unfold m4Of
  rw [← hL.hSB, readArrAt_writeRecs]
  unfold RDo
  funext k
  congr 2
  funext k' c
  have hk := k'.2
  have hjK := hL.hjK
  have hS := hL.hS0
  have h := m3_rec hdist P m₁ R hL O I hw hKw hβ1 hβK hbw hKz hZ8 hjz hmQ π ρ t1 ψ
    ⟨3 * 2 ^ P.j + k'.val, by omega⟩ c
  have hphy : phy P (3 * 2 ^ P.j + k'.val) = P.SB + 3 * k'.val := by
    unfold phy; rw [if_neg (by omega)]; omega
  simp only at h
  rw [hphy] at h
  show m3Of P R O _ ψ (P.SB + 3 * k'.val + c.val) = _
  rw [h]
  unfold preZ
  rw [dif_pos (by omega)]
  rfl
theorem routeTr_eq (π : Equiv.Perm (Fin n)) (ρ : Equiv.Perm (Fin (2 ^ P.K - n)))
    (t1 : (c0I hdist w n P.K).Tape) (ψ : Equiv.Perm (Fin (2 ^ P.K))) :
    routeTr P (m2F P O (m1Of hdist P.K P.Zb (I ∘ ⇑π) t1) R (3 * 2 ^ P.j) ψ) (2 ^ P.K) =
      routeTrD P (natF (Dp hdist P m₁ R O I (hN_of P m₁ hL) (π, ρ, t1) ψ)) (2 ^ P.K) := by
  set m2 := m2F P O (m1Of hdist P.K P.Zb (I ∘ ⇑π) t1) R (3 * 2 ^ P.j) ψ
  set D := Dp hdist P m₁ R O I (hN_of P m₁ hL) (π, ρ, t1) ψ
  have hD : ∀ p, p < 2 ^ P.K → dOf P m2 p = natF D p := fun p hp => by
    rw [dOf_eq hdist P m₁ R hL O I hw hKw hβ1 hβK hbw hKz hZ8 hjz hmQ π ρ t1 ψ ⟨p, hp⟩]
    unfold natF; rw [dif_pos hp]
  unfold routeTr routeTrD
  apply flatMap_range_congr
  intro p hp
  have hs := rSt_spec P m2 (natF D)
    (fun p hp => natF_lt D p hp) (fun p p' hp hp' he => natF_inj D p p' hp hp' he)
    (by have := hL.hT0; omega) (by have := hL.hZb; omega) (by have := hL.hHb; omega) hD p (by omega)
  have hd : dOf P (rSt P m2 p).1 p = dOf P m2 p := by
    unfold dOf
    rw [hs.1 (P.Hb + p / 2 ^ P.β) (fun p' hp' hW => by
      have := wr_range P (natF D) (fun p hp => natF_lt D p hp) (by have := hL.hT0; omega) p' _
        (lt_trans hp' hp) hW
      have := hL.hHb; have := hL.hZb; have := hL.hT0; generalize p / 2 ^ P.β = x at *; omega)]
  show rTrD P p (dOf P (rSt P m2 p).1 p) = rTrD P p (natF D p)
  rw [hd, hD p hp]
theorem run_avg (ex : Rg w → Op w 960) (BW : ℕ) (hw3 : 3 ≤ w)
    (hc1 : P.c1 = c1C hdist n P.K P.Zb (qwOf P) BW)
    (hc2 : P.c2 = c2C P.z P.β P.K (P.Hb - 1) P.Hb R (3 * 2 ^ P.j))
    (hc3 : P.c3 = c3C hdist m₁ P.SB (qwOf P) BW)
    (hB1 : (c0I hdist w n P.K).cost ≤ BW) (hB3 : (c0R hdist w m₁).cost ≤ BW)
    (hC1 : CircOK P.c1) (hC2 : CircOK P.c2) (hC3 : CircOK P.c3) (f : ℕ) :
    (PMF.uniformOfFintype (Equiv.Perm (Fin n))).bind (fun π =>
        (MB P ex).run O (bF P f) zR (loadArr (I ∘ ⇑π))) =
      (PMF.uniformOfFintype (Equiv.Perm (Fin n) × Equiv.Perm (Fin (2 ^ P.K - n)) ×
          (c0I hdist w n P.K).Tape)).bind (fun ω =>
        (PMF.uniformOfFintype (Equiv.Perm (Fin (2 ^ P.K)))).bind (fun ψ =>
          (PMF.uniformOfFintype (c0R hdist w m₁).Tape).map (fun t3 =>
            some (finR, m4Of hdist P m₁ R O (m1Of hdist P.K P.Zb (I ∘ ⇑ω.1) ω.2.2) ψ t3,
              TRm P O R (m1Of hdist P.K P.Zb (I ∘ ⇑ω.1) ω.2.2) ψ)))) := by
  have hN := hN_of P m₁ hL
  have hHb := hL.hHb; have hZb := hL.hZb; have hT0 := hL.hT0; have hSB := hL.hSB
  have hKw' : 2 ^ P.K < 2 ^ w := Nat.pow_lt_pow_right (by norm_num) hKw
  have hbw' : 2 * (P.z * 8) * 2 ^ (P.β - 1) ≤ w := by
    have : 2 * 2 ^ (P.β - 1) = 2 ^ P.β := by rw [← pow_succ']; congr 1; omega
    calc 2 * (P.z * 8) * 2 ^ (P.β - 1) = P.z * 8 * (2 * 2 ^ (P.β - 1)) := by ring
      _ = P.z * 8 * 2 ^ P.β := by rw [this]
      _ ≤ w := hbw
  have hzw : P.z ≤ w := le_trans (by
    have : 1 ≤ 8 * 2 ^ P.β := Nat.one_le_iff_ne_zero.2 (by positivity)
    nlinarith) hbw
  have hz1 : 1 ≤ P.z := by
    by_contra h
    have : P.z = 0 := by omega
    rw [this] at hZ8; norm_num at hZ8
  have hL1 : ∀ π : Equiv.Perm (Fin n), (MB P ex).run O (bF P f) zR (loadArr (I ∘ ⇑π)) =
      (PMF.uniformOfFintype (c0I hdist w n P.K).Tape).bind (fun t1 =>
        (PMF.uniformOfFintype (Equiv.Perm (Fin (2 ^ P.K)))).bind (fun ψ =>
          (PMF.uniformOfFintype (c0R hdist w m₁).Tape).map (fun t3 =>
            some (finR, m4Of hdist P m₁ R O (m1Of hdist P.K P.Zb (I ∘ ⇑π) t1) ψ t3,
              TRm P O R (m1Of hdist P.K P.Zb (I ∘ ⇑π) t1) ψ)))) := by
    intro π
    have hc1L : RunD P.c1 (loadArr (I ∘ ⇑π)) = (PMF.uniformOfFintype (c0I hdist w n P.K).Tape).map
        (m1Of hdist P.K P.Zb (I ∘ ⇑π)) := by
      rw [hc1]
      exact c1_law hdist P.K P.Zb (qwOf P) BW (I ∘ ⇑π) (by omega) (by omega)
        (by unfold qwOf; rw [hN]; omega) hB1
    rw [build_run P ex O _ hw3 hKw' hbw' (by omega) (le_trans hjz hzw) hzw hC1 hC2 hC3 (fun m1 hm1 x hx1 hx2 => by
      rw [hc1L, PMF.support_map] at hm1
      obtain ⟨t1, -, rfl⟩ := hm1
      exact m1_low hdist P m₁ hL (I ∘ ⇑π) t1 x (by omega) (Or.inr (by omega))) f, hc1L, PMF.bind_map]
    congr 1; funext t1
    simp only [Function.comp_apply]
    have hsc : m1Of hdist P.K P.Zb (I ∘ ⇑π) t1 (P.Hb - 1) = Word.zero w :=
      m1_low hdist P m₁ hL (I ∘ ⇑π) t1 _ (by omega) (Or.inr (by omega))
    rw [hc2, c2_law P O _ R (3 * 2 ^ P.j) (hH_pos P m₁ hL) hz1 hβ1 hβK hKw hbw hsc, PMF.bind_map, ← hc2]
    congr 1; funext ψ
    simp only [Function.comp_apply]
    have hwin : ∀ a, qwOf P ≤ a → a < qwOf P + BW →
        (rSt P (m2F P O (m1Of hdist P.K P.Zb (I ∘ ⇑π) t1) R (3 * 2 ^ P.j) ψ) (2 ^ P.K)).1 a = Word.zero w := by
      intro a ha1 _
      unfold qwOf at ha1
      show m3Of P R O _ ψ a = _
      rw [m3_low hdist P m₁ R hL O I hw hKw hβ1 hβK hbw hKz hZ8 hjz hmQ π 1 t1 ψ a (Or.inr (Or.inr ha1))]
      exact m1_low hdist P m₁ hL (I ∘ ⇑π) t1 a (by omega) (Or.inr (by omega))
    rw [hc3, c3_law hdist m₁ P.SB (qwOf P) BW (by unfold qwOf; have := hL.hjK; omega) hB3 _ hwin,
      PMF.map_comp, ← hc3]
    rfl
  simp_rw [hL1]
  rw [PerfORAM.uniform_prod_bind, PMF.bind_bind]
  congr 1; funext π
  rw [PMF.bind_map, PerfORAM.uniform_prod_bind, PMF.bind_bind]
  simp only [Function.comp_apply, PMF.bind_map]
  exact (PMF.bind_const _ _).symm
end st
end SmallX.BM
end
section
set_option autoImplicit false
namespace SmallX.BM
open OblivRAM OblivRAMLib PerfORAM SmallX.EmbedR960 OblivRAMLib2 OblivHT OblivHT2
open SmallX.PLay SmallX.PLaw2 OblivRAMLib2.SecX OblivRAMLib.CkPeel
open OblivCircuit (Circuit uprob Rec readRecs loadRecs)
variable {w : ℕ}
theorem setIn_build : setIn (fun _ => Word.zero w : Regs w 960) buildCmd = zR := by
  funext i; unfold setIn buildCmd zR; split_ifs <;> rfl
theorem placedSet_eq {n N j : ℕ} [Nonempty (Fin n ↪ Fin N)] (m₁ R : ℕ) (hv : Fin n → Option (Bins j))
    (Q Q' : Fin n ↪ Fin N) (hm : nAct (stR R (seqQ hv Q)) ≤ m₁)
    (hm' : nAct (stR R (seqQ hv Q')) ≤ m₁) :
    placedSet (stpB m₁ R hv Q) = placedSet (stpB m₁ R hv Q') := by
  ext i
  rw [mem_placedSet, mem_placedSet]
  show (∃ k, stpB m₁ R hv Q k = some i) ↔ (∃ k, stpB m₁ R hv Q' k = some i)
  rw [placed_stpB R hv m₁ Q hm, placed_stpB R hv m₁ Q' hm']
section st
variable (hdist : OptShuffleAux.DistStmt) (P : BP w) {n : ℕ} (m₁ R : ℕ) (hL : BLay P n m₁)
  (O : Oracle w) (I : Fin n → Elem w)
  (hw : 1 ≤ w) (hKw : P.K < w)
  (hβ1 : 1 ≤ P.β) (hβK : P.β ≤ P.K + 1) (hbw : P.z * 8 * 2 ^ P.β ≤ w)
  (hKz : 2 ^ (P.K + 1) < 2 ^ P.z) (hZ8 : 8 ≤ 2 ^ P.z) (hjz : P.j ≤ P.z)
  (hmQ : ∀ Q : Fin n ↪ Fin (2 ^ P.K),
      OblivRAMLib.CkPeel.nAct (stR R (seqQ (SmallX.hvec (TwoChoice.hsh P.j O) I) Q)) ≤ m₁)
include hL hw hKw hβ1 hβK hbw hKz hZ8 hjz hmQ
noncomputable def finS
    (ω : Equiv.Perm (Fin n) × Equiv.Perm (Fin (2 ^ P.K - n)) × (c0I hdist w n P.K).Tape)
    (ψ : Equiv.Perm (Fin (2 ^ P.K))) (t3 : (c0R hdist w m₁).Tape) : Trace × Regs w 960 × Mem w :=
  (TRm P O R (m1Of hdist P.K P.Zb (I ∘ ⇑ω.1) ω.2.2) ψ, finR,
    m4Of hdist P m₁ R O (m1Of hdist P.K P.Zb (I ∘ ⇑ω.1) ω.2.2) ψ t3)
theorem build_spec [instNeEmbBM13 : Nonempty (Fin n ↪ Fin (2 ^ P.K))] (ex : Rg w → Op w 960) (BW : ℕ) (hw3 : 3 ≤ w) (hnL : n ≤ 3 * 2 ^ P.j)
    (hc1 : P.c1 = c1C hdist n P.K P.Zb (qwOf P) BW)
    (hc2 : P.c2 = c2C P.z P.β P.K (P.Hb - 1) P.Hb R (3 * 2 ^ P.j))
    (hc3 : P.c3 = c3C hdist m₁ P.SB (qwOf P) BW)
    (hB1 : (c0I hdist w n P.K).cost ≤ BW) (hB3 : (c0R hdist w m₁).cost ≤ BW)
    (hC1 : CircOK P.c1) (hC2 : CircOK P.c2) (hC3 : CircOK P.c3) (hm₁w : m₁ < 2 ^ w) (f : ℕ)
    (Rep : Oracle w → (Fin (3 * 2 ^ P.j) → Option (Fin n)) → (Fin n → Elem w) → Regs w 960 → Mem w → Prop)
    (hRep : ∀ (ω : Equiv.Perm (Fin n) × Equiv.Perm (Fin (2 ^ P.K - n)) × (c0I hdist w n P.K).Tape)
      (ψ : Equiv.Perm (Fin (2 ^ P.K))) (t3 : (c0R hdist w m₁).Tape) (P' : Fin n ↪ Fin (2 ^ P.K)),
      Zout hdist P.K I (hN_of P m₁ hL) ω = Zof I P' →
      Rep O (layB m₁ R (SmallX.hvec (TwoChoice.hsh P.j O) I) (P'.trans ψ.symm.toEmbedding))
        (dropS (placedSet (stpB m₁ R (SmallX.hvec (TwoChoice.hsh P.j O) I) (P'.trans ψ.symm.toEmbedding))) I)
        finR (m4Of hdist P m₁ R O (m1Of hdist P.K P.Zb (I ∘ ⇑ω.1) ω.2.2) ψ t3)) :
    ∃ μ : PMF (((Fin n ↪ Fin (2 ^ P.K)) × Equiv.Perm (Fin m₁)) × Trace × Regs w 960 × Mem w),
      (PMF.uniformOfFintype (Equiv.Perm (Fin n))).bind (fun π =>
        (MB P ex).run O (bF P f) (setIn (fun _ => Word.zero w) buildCmd) (loadArr (I ∘ ⇑π))) =
        μ.map (fun x => some (x.2.2.1, x.2.2.2, x.2.1)) ∧
      μ.map (fun x => (x.1, x.2.1)) =
        (PMF.uniformOfFintype ((Fin n ↪ Fin (2 ^ P.K)) × Equiv.Perm (Fin m₁))).bind
          (fun l => ((PMF.uniformOfFintype (Equiv.Perm (Fin (2 ^ P.K)))).map (TRd P)).map fun t => (l, t)) ∧
      ∀ x ∈ μ.support,
        Rep O (layB m₁ R (SmallX.hvec (TwoChoice.hsh P.j O) I) x.1.1)
          (dropS (placedSet (stpB m₁ R (SmallX.hvec (TwoChoice.hsh P.j O) I) x.1.1)) I) x.2.2.1 x.2.2.2 ∧
        readArrAt (3 * n) m₁ x.2.2.2 =
          placeArr I (stpB m₁ R (SmallX.hvec (TwoChoice.hsh P.j O) I) x.1.1 ∘ ⇑x.1.2) := by
  have hN := hN_of P m₁ hL
  have hnN : n ≤ 2 ^ P.K := hL.hnK
  set F := TwoChoice.hsh P.j O
  set hv := SmallX.hvec F I
  have hinj : ∀ (Q : Fin n ↪ Fin (2 ^ P.K)) p q i, stpB m₁ R hv Q p = some i →
      stpB m₁ R hv Q q = some i → p = q := fun Q => (layB_ok m₁ R hnL hv Q).2.1
  have hI : ∀ (Q : Fin n ↪ Fin (2 ^ P.K)) k i, stpB m₁ R hv Q k = some i → (I i).isSome = true := by
    intro Q k i h
    have := ((layB_ok m₁ R hnL hv Q).2.2.2 i).2 (Or.inr ⟨k, h⟩)
    simpa [hv, SmallX.hvec] using this
  have h5 := fun x => rd_law hdist hw hm₁w x
  have h2 := zout_law hdist hw P.K I hN (hNw_of P m₁ hL hw hKw)
  have hpre := hpre_eq P m₁ R hL O I hmQ
  set Zo := Zout hdist P.K I hN
  set Fin3 := finS hdist P m₁ R O I
  set stOf : Trace × Regs w 960 × Mem w → Fin m₁ → Elem w := fun s => readArrAt (3 * n) m₁ s.2.2
  have hst : ∀ ω ψ t, stOf (Fin3 ω ψ t) = RDo hdist t (preZ P m₁ R F (Zo ω) ψ) := by
    intro ω ψ t
    exact hst_eq hdist P m₁ R hL O I hw hKw hβ1 hβK hbw hKz hZ8 hjz hmQ ω.1 ω.2.1 ω.2.2 ψ t
  have htr : ∀ ω ψ t, (Fin3 ω ψ t).1 = TRd P (Gm m₁ R (eOf F (Zo ω) ψ) * ψ⁻¹) := by
    intro ω ψ t
    show TRm P O R _ ψ = _
    unfold TRm TRd
    rw [routeTr_eq hdist P m₁ R hL O I hw hKw hβ1 hβK hbw hKz hZ8 hjz hmQ ω.1 ω.2.1 ω.2.2 ψ]
    rfl
  refine ⟨latMu I F R hnN Zo Fin3 stOf, ?_, ?_, ?_⟩
  · rw [setIn_build, run_avg hdist P m₁ R hL O I hw hKw hβ1 hβK hbw hKz hZ8 hjz hmQ ex BW hw3 hc1 hc2 hc3
      hB1 hB3 hC1 hC2 hC3 f]
    unfold latMu
    simp only [PMF.map_bind]
    refine congrArg (PMF.bind _) (funext fun ω => ?_)
    refine congrArg (PMF.bind _) (funext fun ψ => ?_)
    rw [← PMF.bind_pure_comp]
    refine congrArg (PMF.bind _) (funext fun t => ?_)
    rw [PMF.map_comp]
    exact (PMF.map_const _ _).symm
  · exact lat_law I F R (RDo hdist) h5 hmQ hinj hI hnN Zo h2 (Gm m₁ R) (TRd P) (preZ P m₁ R F) hpre
      Fin3 stOf (fun s => s.1) hst htr
  · intro x hx
    obtain ⟨ω, ψ, t, P', hx2, hZ, hlay, hstx⟩ :=
      lat_supp I F R (RDo hdist) h5 hmQ hinj hnN Zo h2 (preZ P m₁ R F) hpre Fin3 stOf hst x hx
    refine ⟨?_, hstx⟩
    have hR := hRep ω ψ t P' hZ
    rw [hlay, placedSet_eq m₁ R hv x.1.1 (P'.trans ψ.symm.toEmbedding) (hmQ _) (hmQ _), hx2]
    exact hR
end st
end SmallX.BM
end
section
namespace OptCompactLib
open OblivCircuit
instance instInhabitedWord (w : ℕ) : Inhabited (Word w) := ⟨Word.zero w⟩
end OptCompactLib
end
section
namespace OblivRAMLib.CExt
def markF (n : ℕ) (y : ℕ → ℕ) (r : ℕ) : ℕ :=
  if 0 < r ∧ y (r - 1) % 2 = 0 ∧ y (r - 1) < 2 * n ∧ y r = y (r - 1) + 1 then 2 * n else y r
end OblivRAMLib.CExt
end
section
namespace OblivRAMLib.CExt
open OblivCircuit OptCompact OptCompactLib
section Pass
variable {W : Type} [Inhabited W]
structure CG (W : Type) where
  t : ℕ
  src : List ℕ
  φ : W → List W → W
noncomputable def cellC (g : CG W) : Circuit W :=
  opC (g.t :: g.src).dedup (List.nodup_dedup _)
    (fun mem x => if x = g.t then g.φ (mem g.t) (g.src.map mem) else mem x)
theorem runD_cellC (g : CG W) (mem : ℕ → W) :
    runD (cellC g) mem = Function.update mem g.t (g.φ (mem g.t) (g.src.map mem)) := by
  unfold cellC; rw [runD_opC]; funext x
  have hr : ∀ a ∈ g.t :: g.src, restrictL (g.t :: g.src).dedup mem a = mem a := by
    intro a ha; unfold restrictL; rw [if_pos (List.mem_dedup.2 ha)]
  have hsrc : g.src.map (restrictL (g.t :: g.src).dedup mem) = g.src.map mem :=
    List.map_congr_left (fun a ha => hr a (List.mem_cons_of_mem _ ha))
  rw [Function.update_apply]
  by_cases hx : x = g.t
  · subst hx
    rw [if_pos (List.mem_dedup.2 (by simp)), if_pos rfl, if_pos rfl, hsrc, hr _ (by simp)]
  · rw [if_neg hx]
    split_ifs with h
    · exact hr x (List.mem_dedup.1 h)
    · rfl
theorem cost_cellC (g : CG W) : Circuit.cost (cellC g) ≤ g.src.length + 1 := by
  unfold cellC; rw [cost_opC]
  have := (List.dedup_sublist (g.t :: g.src)).length_le
  simpa using this
theorem det_cellC (g : CG W) : Circuit.Deterministic (cellC g) := det_opC _ _ _
theorem arity_cellC (g : CG W) {K : ℕ} (hK : g.src.length + 1 ≤ K) :
    Circuit.MaxArity (cellC g) K := by
  apply arity_opC
  have := (List.dedup_sublist (g.t :: g.src)).length_le
  simp at this; omega
noncomputable def passC (gs : List (CG W)) : Circuit W := seqC (gs.map cellC)
theorem runD_passC_cons (g : CG W) (gs : List (CG W)) (mem : ℕ → W) :
    runD (passC (g :: gs)) mem = runD (passC gs) (runD (cellC g) mem) := by
  simp only [passC, List.map_cons, seqC, List.flatten_cons]; rw [runD_append]
theorem det_passC (gs : List (CG W)) : Circuit.Deterministic (passC gs) :=
  det_seqC _ (fun c hc => by
    obtain ⟨g, _, rfl⟩ := List.mem_map.1 hc; exact det_cellC g)
theorem arity_passC (gs : List (CG W)) {K : ℕ} (hK : ∀ g ∈ gs, g.src.length + 1 ≤ K) :
    Circuit.MaxArity (passC gs) K :=
  arity_seqC _ (fun c hc => by
    obtain ⟨g, hg, rfl⟩ := List.mem_map.1 hc; exact arity_cellC g (hK g hg))
theorem cost_passC (gs : List (CG W)) {B : ℕ} (hB : ∀ g ∈ gs, g.src.length + 1 ≤ B) :
    Circuit.cost (passC gs) ≤ gs.length * B := by
  have := cost_seqC_le (gs.map cellC) B (fun c hc => by
    obtain ⟨g, hg, rfl⟩ := List.mem_map.1 hc; exact (cost_cellC g).trans (hB g hg))
  simpa [passC] using this
end Pass
section Extract
variable {w : ℕ}
def wN (w m : ℕ) : Word w := OblivRAM.Word.ofNat w m
theorem wN_val {m : ℕ} (h : m < 2 ^ w) : (wN w m).val = m := Nat.mod_eq_of_lt h
end Extract
end OblivRAMLib.CExt
end
section
namespace OblivRAMLib.CkLevel
open OblivCircuit OptCompact OptCompactLib OblivRAMLib.CExt
open OblivRAMLib.CkPeel
variable {w : ℕ}
theorem pos_split {n p : ℕ} (hp : p < 2 * n) : ∃ (i : Fin n) (t : Fin 2), p = 2 * i + t :=
  ⟨⟨p / 2, by omega⟩, ⟨p % 2, by omega⟩, by simp; omega⟩
theorem card_pos (n : ℕ) (P : ℕ → Prop) [DecidablePred P] :
    ((Finset.range (2 * n)).filter P).card =
      (Finset.univ.filter fun x : Fin n × Fin 2 => P (2 * x.1 + x.2)).card := by
  symm
  apply Finset.card_bij (fun x _ => 2 * (x.1 : ℕ) + x.2)
  · intro x hx
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_range] at hx ⊢
    exact ⟨by have := x.1.2; have := x.2.2; omega, hx⟩
  · intro x _ y _ h
    have h1 : (x.1 : ℕ) = y.1 := by have := x.2.2; have := y.2.2; omega
    have h2 : (x.2 : ℕ) = y.2 := by omega
    exact Prod.ext (Fin.ext h1) (Fin.ext h2)
  · intro p hp
    simp only [Finset.mem_filter, Finset.mem_range] at hp
    obtain ⟨i, t, rfl⟩ := pos_split hp.1
    exact ⟨(i, t), by simp [hp.2], rfl⟩
def gz : Word w := Word.zero w
def heavyB (N p : ℕ) (l : List (Word w)) : Prop :=
  ∃ a < 4, 3 ≤ p + a ∧ p + a < N ∧ l.getD a gz = l.getD 3 gz ∧ l.getD (a + 3) gz = l.getD 3 gz
instance instFlatX21 (N p : ℕ) (l : List (Word w)) : Decidable (heavyB N p l) := by
  unfold heavyB; infer_instance
end OblivRAMLib.CkLevel
end
section
set_option autoImplicit false
namespace OblivRAMLib.CkPlace
open OblivCircuit OptCompact OptCompactLib OblivRAMLib.CExt
open OblivRAMLib.CkLevel
open OblivRAMLib.CkPeel
variable {w : ℕ}
def TabRep {n : ℕ} (T0 B sp : ℕ) (X : Fin n → OblivHT.Elem w) (b : Fin n → Fin 2 → ℕ)
    (m : ℕ → Word w) : Prop :=
  (∀ z, z < 3 * B + 3 + sp → m (T0 + 4 * z) = wN w 1 →
    ∃ h : (m (T0 + 4 * z + 3)).val < n,
      X ⟨_, h⟩ = some (m (T0 + 4 * z + 1), m (T0 + 4 * z + 2)) ∧
      ((z < 3 * B ∧ (z / 3 = b ⟨_, h⟩ 0 ∨ z / 3 = b ⟨_, h⟩ 1)) ∨ 3 * B + 3 ≤ z)) ∧
  (∀ z z', z < 3 * B + 3 + sp → z' < 3 * B + 3 + sp → m (T0 + 4 * z) = wN w 1 →
    m (T0 + 4 * z') = wN w 1 → m (T0 + 4 * z + 3) = m (T0 + 4 * z' + 3) → z = z') ∧
  (∀ i : Fin n, X i ≠ none → ∃ z, z < 3 * B + 3 + sp ∧ m (T0 + 4 * z) = wN w 1 ∧
    (m (T0 + 4 * z + 3)).val = i)
end OblivRAMLib.CkPlace
end
section
set_option autoImplicit false
namespace OblivRAMLib.CkPos
open OblivCircuit OptCompact OptCompactLib OblivRAMLib.CExt
def PosAr {W : Type} (c : Circuit W) : Prop := ∀ g ∈ c, 1 ≤ g.k
variable {W : Type}
theorem length_le_cost : ∀ c : Circuit W, PosAr c → c.length ≤ c.cost
  | [], _ => by simp
  | g :: c, h => by
    have h1 := h g (by simp)
    have h2 := length_le_cost c (fun g' hg' => h g' (by simp [hg']))
    simp only [List.length_cons, Circuit.cost, List.map_cons, List.sum_cons] at h2 ⊢
    omega
theorem pos_seqC (cs : List (Circuit W)) (h : ∀ c ∈ cs, PosAr c) : PosAr (seqC cs) := by
  intro g hg
  simp only [seqC, List.mem_flatten] at hg
  obtain ⟨c, hc, hg⟩ := hg
  exact h c hc g hg
theorem pos_opC [Inhabited W] (L : List ℕ) (hL : L.Nodup) (G : (ℕ → W) → (ℕ → W)) (hne : L ≠ []) :
    PosAr (opC L hL G) := by
  intro g hg; simp [opC] at hg; subst hg
  simp only [gateOf]; exact List.length_pos_of_ne_nil hne
theorem pos_cellC [Inhabited W] (g : CG W) : PosAr (cellC g) := by
  unfold cellC; apply pos_opC
  intro h; have : g.t ∈ (g.t :: g.src).dedup := List.mem_dedup.2 (by simp)
  rw [h] at this; simp at this
theorem pos_passC [Inhabited W] (gs : List (CG W)) : PosAr (passC gs) := by
  unfold passC; apply pos_seqC; intro c hc
  obtain ⟨g, -, rfl⟩ := List.mem_map.1 hc; exact pos_cellC g
variable {w : ℕ}
open OblivRAMLib.CkLevel
open OblivRAMLib.CkPlace
end OblivRAMLib.CkPos
end
section
namespace OblivRAMLib2.Embed3
open OblivRAM OblivRAMLib
variable {w : ℕ}
abbrev Circ (w : ℕ) := OblivCircuit.Circuit (Word w)
def iJ : Fin (960 + 3) := 961
def iG : Fin (960 + 3) := 962
def iGh : Fin (960 + 3) := 960
end OblivRAMLib2.Embed3
end
section
set_option autoImplicit false
namespace OblivRAMLib2.CkxMach
open OblivRAMLib
open OblivRAM OblivHT OblivRAMLib2.ScanHT2 OblivRAMLib2.Embed3
variable {w K : ℕ}
def hc : Fin (960 + 3) := 21
def hk : Fin (960 + 3) := 22
def hb0 : Fin (960 + 3) := 23
def hb1 : Fin (960 + 3) := 24
def zR : Rg w := fun _ => Word.zero w
def hS (i : ℕ) : Rg w := Function.update zR hc (Word.ofNat w i)
def hv (j : ℕ) (O : Oracle w) (m : Mem w) (i t : ℕ) : Word w :=
  Word.ofNat w (red w j (O (if t = 0 then TwoChoice.hp0 (m (3 * i + 1))
    else TwoChoice.hp1 (m (3 * i + 1))))).val
def RegOK (r : Rg w) : Prop :=
  r iP = Word.zero w ∧ r iI = Word.zero w ∧ r iF = Word.zero w ∧ r iGh = Word.zero w ∧
    r iJ = Word.zero w ∧ r iG = Word.zero w
end OblivRAMLib2.CkxMach
end
section
set_option autoImplicit false
namespace OblivRAMLib2.CkxLook
open OblivRAMLib
open OblivRAM OblivHT OblivRAMLib2.ScanHT2 OblivRAMLib.CExt OblivRAMLib.CkPlace
variable {w n : ℕ}
section tab
variable (T0 B sp : ℕ) (X : Fin n → Elem w) (b b' : Fin n → Fin 2 → ℕ) (m : Mem w) (k : Word w)
  (Zs : ℕ → Prop) [DecidablePred Zs]
  (hT : TabRep T0 B sp X b m)
  (hZ : ∀ a, Zs a → ∃ z, z < 3 * B + 3 + sp ∧ a = T0 + 4 * z ∧ m a = wN w 1 ∧ m (a + 1) = k)
  (hC : ∀ z, z < 3 * B + 3 + sp → m (T0 + 4 * z) = wN w 1 → m (T0 + 4 * z + 1) = k →
    Zs (T0 + 4 * z))
include hT hZ hC
theorem tab_after (hone : wN w 1 ≠ Word.zero w)
    (hbb : ∀ i, unvisited X [some k] i ≠ none → b' i = b i) :
    TabRep T0 B sp (unvisited X [some k]) b'
      (fun a => if Zs a then Word.zero w else m a) := by
  classical
  obtain ⟨R1, R2, R3⟩ := hT
  have hc : ∀ z c, 1 ≤ c → c < 4 →
      (if Zs (T0 + 4 * z + c) then Word.zero w else m (T0 + 4 * z + c)) = m (T0 + 4 * z + c) :=
    fun z c h1 h4 => if_neg (fun h => by obtain ⟨z', -, he, -⟩ := hZ _ h; omega)
  have hf : ∀ z, (if Zs (T0 + 4 * z) then Word.zero w else m (T0 + 4 * z)) = wN w 1 →
      ¬ Zs (T0 + 4 * z) ∧ m (T0 + 4 * z) = wN w 1 := by
    intro z h
    by_cases hz : Zs (T0 + 4 * z)
    · rw [if_pos hz] at h; exact absurd h.symm hone
    · rw [if_neg hz] at h; exact ⟨hz, h⟩
  refine ⟨fun z hz hfl => ?_, fun z z' hz hz' hfl hfl' he => ?_, fun i hi => ?_⟩
  · obtain ⟨hnz, hfl⟩ := hf z hfl
    simp only [hc z 1 le_rfl (by norm_num), hc z 2 (by norm_num) (by norm_num),
      hc z 3 (by norm_num) (by norm_num)]
    obtain ⟨h, hX, hbin⟩ := R1 z hz hfl
    have hk : m (T0 + 4 * z + 1) ≠ k := fun e => hnz (hC z hz hfl e)
    have hU : unvisited X [some k] ⟨_, h⟩ = some (m (T0 + 4 * z + 1), m (T0 + 4 * z + 2)) :=
      (unvisited_some X _ _ _ _).mpr ⟨hX, by simpa using hk⟩
    refine ⟨h, hU, ?_⟩
    rw [hbb _ (by rw [hU]; simp)]; exact hbin
  · obtain ⟨-, hfl⟩ := hf z hfl
    obtain ⟨-, hfl'⟩ := hf z' hfl'
    simp only [hc z 3 (by norm_num) (by norm_num), hc z' 3 (by norm_num) (by norm_num)] at he
    exact R2 z z' hz hz' hfl hfl' he
  · obtain ⟨⟨k', v⟩, hU⟩ := Option.ne_none_iff_exists'.mp hi
    obtain ⟨hXi, hk'⟩ := (unvisited_some X _ _ _ _).mp hU
    obtain ⟨z, hz, hfl, hidx⟩ := R3 i (by rw [hXi]; simp)
    refine ⟨z, hz, ?_, by simp only [hc z 3 (by norm_num) (by norm_num)]; exact hidx⟩
    have hnz : ¬ Zs (T0 + 4 * z) := by
      intro hZz
      obtain ⟨h, hX, -⟩ := R1 z hz hfl
      obtain ⟨z', -, he, -, hkk⟩ := hZ _ hZz
      have : (⟨_, h⟩ : Fin n) = i := Fin.ext hidx
      rw [this, hXi] at hX
      simp only [Option.some.injEq, Prod.mk.injEq] at hX
      apply hk'; simp [hX.1, hkk]
    show (if Zs (T0 + 4 * z) then Word.zero w else m (T0 + 4 * z)) = wN w 1
    rw [if_neg hnz]; exact hfl
theorem found_iff : (∃ a, Zs a) ↔ ∃ i v, X i = some (k, v) := by
  obtain ⟨R1, -, R3⟩ := hT
  constructor
  · rintro ⟨a, ha⟩
    obtain ⟨z, hz, rfl, hfl, hk⟩ := hZ a ha
    obtain ⟨h, hX, -⟩ := R1 z hz hfl
    exact ⟨_, _, by rw [hX, hk]⟩
  · rintro ⟨i, v, hi⟩
    obtain ⟨z, hz, hfl, hidx⟩ := R3 i (by rw [hi]; simp)
    obtain ⟨h, hX, -⟩ := R1 z hz hfl
    have : (⟨_, h⟩ : Fin n) = i := Fin.ext hidx
    rw [this, hi] at hX
    simp only [Option.some.injEq, Prod.mk.injEq] at hX
    exact ⟨_, hC z hz hfl hX.1.symm⟩
theorem value_of (hD : DistinctKeys X) (a : ℕ) (ha : Zs a) (i : Fin n) (v : Word w)
    (hi : X i = some (k, v)) : m (a + 2) = v := by
  obtain ⟨R1, -, -⟩ := hT
  obtain ⟨z, hz, rfl, hfl, hk⟩ := hZ a ha
  obtain ⟨h, hX, -⟩ := R1 z hz hfl
  rw [hk] at hX
  have := hD _ _ _ _ _ hX hi
  rw [this, hi] at hX
  simp only [Option.some.injEq, Prod.mk.injEq] at hX
  exact hX.2.symm
end tab
end OblivRAMLib2.CkxLook
end
section
set_option autoImplicit false
namespace OblivRAMLib2.CkxLook
open OblivRAMLib
open OblivRAM OblivHT OblivRAMLib2.ScanHT2 OblivRAMLib.CExt OblivRAMLib.CkPlace OblivRAMLib2.CkxMach
open OblivRAMLib2.Embed3
variable {w n : ℕ}
def lay (j T0 P sp : ℕ) : CLook4.Lay := ⟨j, T0, T0 + 4 * (6 * P + 3), T0 + 4 * (6 * P), sp⟩
theorem slot_z (j T0 P sp b0 b1 i : ℕ) (hb0 : b0 < 2 * P) (hb1 : b1 < 2 * P) (hi : i < sp + 6) :
    ∃ z, z < 6 * P + 3 + sp ∧ CLook4.slotBase (lay j T0 P sp) b0 b1 i = T0 + 4 * z := by
  simp only [CLook4.slotBase, lay]
  split_ifs with h1 h2 h3
  · exact ⟨3 * b0 + i, by omega, rfl⟩
  · exact ⟨6 * P + (i - 3), by omega, by omega⟩
  · exact ⟨3 * b1 + (i - 3), by omega, rfl⟩
  · exact ⟨6 * P + 3 + (i - 6), by omega, by omega⟩
theorem slot_cover (j T0 P sp b0 b1 z : ℕ) (hz : z < 6 * P + 3 + sp)
    (h : (z < 3 * (2 * P) ∧ (z / 3 = b0 ∨ z / 3 = b1)) ∨ 3 * (2 * P) + 3 ≤ z) :
    ∃ i, i < sp + 6 ∧ CLook4.slotBase (lay j T0 P sp) b0 b1 i = T0 + 4 * z := by
  simp only [CLook4.slotBase, lay]
  rcases h with ⟨hz6, h0 | h1⟩ | hs
  · refine ⟨z % 3, by omega, ?_⟩
    rw [if_pos (by omega)]; omega
  · by_cases hb : b1 = b0
    · refine ⟨z % 3, by omega, ?_⟩
      rw [if_pos (by omega)]; omega
    · refine ⟨3 + z % 3, by omega, ?_⟩
      rw [if_neg (by omega), if_pos (by omega), if_neg hb]; omega
  · refine ⟨6 + (z - (6 * P + 3)), by omega, ?_⟩
    rw [if_neg (by omega), if_neg (by omega)]; omega
theorem stC_keep (L : CLook4.Lay) (p : Rg w × Mem w) (x : Fin (960 + 3))
    (hx : x ≠ iP ∧ x ≠ iI ∧ x ≠ iV0 ∧ x ≠ iV1 ∧ x ≠ iV2 ∧ x ≠ iF ∧ x ≠ iA) :
    ∀ j, (CLook4.stC L p j).1 x = p.1 x
  | 0 => rfl
  | j + 1 => by
    obtain ⟨h1, h2, h3, h4, h5, h6, h7⟩ := hx
    simp only [CLook4.stC, CLook4.bodyC, CLook4.afterC, rd]
    rw [Function.update_of_ne h1, Function.update_of_ne h2, Function.update_of_ne h7,
      Function.update_of_ne h6, Function.update_of_ne h1, Function.update_of_ne h5,
      Function.update_of_ne h1, Function.update_of_ne h4, Function.update_of_ne h1,
      Function.update_of_ne h3]
    exact stC_keep L p x ⟨h1, h2, h3, h4, h5, h6, h7⟩ j
def Rep (j T0 P sp : ℕ) (O : Oracle w) (X : Fin n → Elem w) (r : Rg w) (m : Mem w) : Prop :=
  RegOK r ∧ TabRep T0 (2 * P) sp X (CkGood.bOf j O X) m ∧ DistinctKeys X
theorem regs_keep (L : CLook4.Lay) (r : Rg w) (m : Mem w) (B0 B1 : Fin (2 ^ L.j)) (J : ℕ)
    (x : Fin (960 + 3)) (hx : x = iGh ∨ x = iJ ∨ x = iG) :
    CLook4.finL (CLook4.stC L (CLook4.r0Of L r B0 B1, m) J).1 x = r x := by
  have hne : x ≠ 0 ∧ x ≠ 1 ∧ x ≠ 2 ∧ x ≠ iP ∧ x ≠ iI ∧ x ≠ iF ∧ x ≠ iV0 ∧ x ≠ iV1 ∧ x ≠ iV2 ∧
      x ≠ iA ∧ x ≠ CLook4.iQ ∧ x ≠ CLook4.iB0 ∧ x ≠ CLook4.iB1 := by
    rcases hx with rfl | rfl | rfl <;> decide
  obtain ⟨n0, n1, n2, nP, nI, nF, nV0, nV1, nV2, nA, nQ, nB0, nB1⟩ := hne
  simp only [CLook4.finL]
  rw [Function.update_of_ne nF, Function.update_of_ne nI, Function.update_of_ne nP,
    Function.update_of_ne n2, Function.update_of_ne n1, Function.update_of_ne n0,
    stC_keep L _ x ⟨nP, nI, nV0, nV1, nV2, nF, nA⟩ J]
  show CLook4.r0Of L r B0 B1 x = r x
  unfold CLook4.r0Of CLook4.start
  rw [Function.update_of_ne nP, Function.update_of_ne n2, Function.update_of_ne nQ,
    Function.update_of_ne nB1, Function.update_of_ne nP, Function.update_of_ne nB0]
theorem distinct_unv (X : Fin n → Elem w) (hD : DistinctKeys X) (Q : List (Option (Word w))) :
    DistinctKeys (unvisited X Q) := by
  intro i i' k v v' h h'
  exact hD i i' k v v' ((unvisited_some X Q i k v).mp h).1 ((unvisited_some X Q i' k v').mp h').1
theorem bOf_unv (j : ℕ) (O : Oracle w) (X : Fin n → Elem w) (Q : List (Option (Word w))) (i : Fin n)
    (h : unvisited X Q i ≠ none) : CkGood.bOf j O (unvisited X Q) i = CkGood.bOf j O X i := by
  rcases unvisited_none_or X Q i with e | e
  · exact absurd e h
  · funext t; unfold CkGood.bOf; rw [e]
end OblivRAMLib2.CkxLook
end
section
set_option autoImplicit false
namespace OblivRAMLib2.CkxLook
open OblivRAMLib
open OblivRAM OblivHT OblivRAMLib2.ScanHT2 OblivRAMLib.CExt OblivRAMLib.CkPlace OblivRAMLib2.CkxMach
open OblivRAMLib2.Embed3
variable {w n : ℕ}
theorem lookup_specX (j T0 P sp : ℕ) (hw : 2 ≤ w) (h4 : 4 < 2 ^ w) (hS : sp + 6 < 2 ^ w) (hjw : j ≤ w)
    (hPj : 2 * P = 2 ^ j) (M : Machine w 960)
    (hM : ∀ r : Rg w, r 0 = one w → r 2 ≠ CLook4.four w → r 2 ≠ two w → M.step r = CLook4.lstep (lay j T0 P sp) r)
    (hH : ∀ r : Rg w, r 2 = CLook4.four w → M.step r = .halt) (f : ℕ) (hf : (sp + 6) * 4 + 3 < f)
    (O : Oracle w) (X : Fin n → Elem w) (r : Rg w) (m : Mem w) (k : Word w)
    (hR : Rep j T0 P sp O X r m) :
    ∃ r' m', M.run O f (setIn r (lookupCmd (some k))) m =
        PMF.pure (some (r', m', CLook4.LT (lay j T0 P sp) (TwoChoice.hsh j O k))) ∧
      answer r' = idealAnswer X (some k) ∧ Rep j T0 P sp O (unvisited X [some k]) r' m' ∧
      (∀ a, m' a = m a ∨ (m' a = Word.zero w ∧ ∃ z, a = T0 + 4 * z)) := by
  classical
  obtain ⟨⟨oP, oI, oF, oGh, oJ, oG⟩, hT, hD⟩ := hR
  have hone : wN w 1 ≠ Word.zero w := fun h => one_ne_zero' hw h
  set L := lay j T0 P sp with hLdef
  set r1 := setIn r (lookupCmd (some k)) with hr1
  have r10 : r1 0 = one w := by simp [r1, setIn, lookupCmd, one]
  have r11 : r1 1 = k := by simp [r1, setIn, lookupCmd]
  have r12 : r1 2 = one w := by simp [r1, setIn, lookupCmd, one]
  have r1x : ∀ x : Fin (960 + 3), 3 ≤ x.val → r1 x = r x := by
    intro x hx; simp only [r1, setIn]; rw [dif_neg (by omega)]
  have hL1 : L.T0 + 12 * 2 ^ L.j ≤ L.SCR := by simp only [L, lay]; rw [← hPj]; omega
  have hL2 : L.SCR + 12 ≤ L.S0 := by simp only [L, lay]; omega
  have hnS : CLook4.nS L = sp + 6 := rfl
  have hSL : CLook4.nS L < 2 ^ w := by rw [hnS]; exact hS
  have hP1 : r1 iP = Word.zero w := by rw [r1x iP (by decide)]; exact oP
  have hI1 : r1 iI = Word.zero w := by rw [r1x iI (by decide)]; exact oI
  have hF1 : r1 iF = Word.zero w := by rw [r1x iF (by decide)]; exact oF
  have ex := CLook4.lookup_real_exec L hw h4 hSL M hM hjw hH O r1 m r10 r12 hP1 hI1 hF1 hL1 hL2 f
    (by rw [hnS]; omega)
  set B := TwoChoice.hsh j O k with hB
  obtain ⟨g0, g1, g2, gP, gI, gF, gQ, gB0, gB1⟩ := CLook4.r0Of_spec L hjw r1 B.1 B.2 r10 hI1 hF1
  set r0 := CLook4.r0Of L r1 B.1 B.2 with hr0
  have hb0 : B.1.val < 2 * P := by rw [hPj]; exact B.1.isLt
  have hb1 : B.2.val < 2 * P := by rw [hPj]; exact B.2.isLt
  have hDj : CLook4.Disj L r0 := CLook4.disj_of L hL1 hL2 r0 (by rw [gB0]; exact B.1.isLt)
    (by rw [gB1]; exact B.2.isLt)
  obtain ⟨-, -, -, hF01, hFiff, hFA, hmem⟩ := CLook4.invC L r0 m hw hSL gP gI gF hDj
    (CLook4.nS L) le_rfl
  set p := CLook4.stC L (r0, m) (CLook4.nS L) with hp
  have hq : ∀ i, CLook4.q L r0 i = CLook4.slotBase L B.1.val B.2.val i := by
    intro i; simp only [CLook4.q, CLook4.base, gB0, gB1]
  set Zs : ℕ → Prop := fun a => ∃ i < CLook4.nS L, a = CLook4.q L r0 i ∧ CLook4.Mi L r0 m i
  have hp2 : p.2 = fun a => if Zs a then Word.zero w else m a := funext hmem
  have hZ : ∀ a, Zs a → ∃ z, z < 3 * (2 * P) + 3 + sp ∧ a = T0 + 4 * z ∧ m a = wN w 1 ∧
      m (a + 1) = k := by
    rintro a ⟨i, hi, rfl, hM1, hM2, -⟩
    obtain ⟨z, hz, he⟩ := slot_z j T0 P sp B.1.val B.2.val i hb0 hb1 (by rw [← hnS]; exact hi)
    refine ⟨z, by omega, by rw [hq, he], hM1, by rw [hM2, g1, r11]⟩
  have hC : ∀ z, z < 3 * (2 * P) + 3 + sp → m (T0 + 4 * z) = wN w 1 →
      m (T0 + 4 * z + 1) = k → Zs (T0 + 4 * z) := by
    intro z hz hfl hk
    obtain ⟨h, hX, hbin⟩ := hT.1 z hz hfl
    rw [hk] at hX
    have e0 : CkGood.bOf j O X ⟨_, h⟩ 0 = B.1.val := by
      simp [CkGood.bOf, hX, CuckooHT.keyOf, B]
    have e1 : CkGood.bOf j O X ⟨_, h⟩ 1 = B.2.val := by
      simp [CkGood.bOf, hX, CuckooHT.keyOf, B]
    rw [e0, e1] at hbin
    obtain ⟨i, hi, he⟩ := slot_cover j T0 P sp B.1.val B.2.val z (by omega) hbin
    refine ⟨i, by rw [hnS]; exact hi, by rw [hq, he], ?_, ?_, by rw [gQ, r12]⟩
    · rw [hq, he]; exact hfl
    · rw [hq, he, g1, r11]; exact hk
  have htab := tab_after T0 (2 * P) sp X (CkGood.bOf j O X) (CkGood.bOf j O (unvisited X [some k]))
    m k Zs hT hZ hC hone (fun i h => bOf_unv j O X _ i h)
  refine ⟨CLook4.finL p.1, p.2, ex, ?_, ⟨?_, by rw [hp2]; exact htab, distinct_unv X hD _⟩, ?_⟩
  rotate_left 2
  · intro a
    rw [hp2]
    by_cases hza : Zs a
    · right
      obtain ⟨z, -, hz, -⟩ := hZ a hza
      exact ⟨by simp only [if_pos hza], z, hz⟩
    · left; simp only [if_neg hza]
  ·
    have hfin0 : CLook4.finL p.1 0 = if p.1 iF = one w then one w else Word.zero w := by
      simp [CLook4.finL, iP, iI, iF]
    have hfin1 : CLook4.finL p.1 1 = p.1 iA := by simp [CLook4.finL, iP, iI, iF]
    unfold answer
    rw [hfin0, hfin1]
    by_cases hfound : ∃ i v, X i = some (k, v)
    · obtain ⟨a, ha⟩ := (found_iff T0 (2 * P) sp X (CkGood.bOf j O X) m k Zs hT hZ hC).mpr hfound
      obtain ⟨i0, hi0, -, hMi⟩ := ha
      have hF : p.1 iF = one w := hFiff.mpr ⟨i0, hi0, hMi⟩
      obtain ⟨i1, hi1, hM1, hA⟩ := hFA hF
      rw [if_pos hF, if_pos (show one w = Word.ofNat w 1 from rfl), hA]
      simp only [idealAnswer, dif_pos hfound]
      congr 1
      exact value_of T0 (2 * P) sp X (CkGood.bOf j O X) m k Zs hT hZ hC hD _
        ⟨i1, hi1, rfl, hM1⟩ _ _ (Classical.choose_spec (Classical.choose_spec hfound))
    · have hF : p.1 iF ≠ one w := by
        intro hF
        obtain ⟨i0, hi0, hMi⟩ := hFiff.mp hF
        exact hfound ((found_iff T0 (2 * P) sp X (CkGood.bOf j O X) m k Zs hT hZ hC).mp
          ⟨_, i0, hi0, rfl, hMi⟩)
      rw [if_neg hF, if_neg (fun h => hone (h.symm))]
      simp only [idealAnswer, dif_neg hfound]
  · refine ⟨by simp [CLook4.finL, iP, iI, iF], by simp [CLook4.finL, iP, iI, iF], by simp [CLook4.finL, iP, iI, iF], ?_, ?_, ?_⟩
    · rw [regs_keep L r1 m B.1 B.2 _ _ (Or.inl rfl), r1x _ (by decide)]; exact oGh
    · rw [regs_keep L r1 m B.1 B.2 _ _ (Or.inr (Or.inl rfl)), r1x _ (by decide)]; exact oJ
    · rw [regs_keep L r1 m B.1 B.2 _ _ (Or.inr (Or.inr rfl)), r1x _ (by decide)]; exact oG
theorem lookupNone_specX (j T0 P sp : ℕ) (hw : 2 ≤ w) (h4 : 4 < 2 ^ w) (hS : sp + 6 < 2 ^ w) (hjw : j ≤ w)
    (hPj : 2 * P = 2 ^ j) (M : Machine w 960)
    (hM : ∀ r : Rg w, r 0 = one w → r 2 ≠ CLook4.four w → r 2 ≠ two w → M.step r = CLook4.lstep (lay j T0 P sp) r)
    (hH : ∀ r : Rg w, r 2 = CLook4.four w → M.step r = .halt) (f : ℕ) (hf : (sp + 6) * 4 + 3 < f)
    (O : Oracle w) (X : Fin n → Elem w) (r : Rg w) (m : Mem w)
    (hR : Rep j T0 P sp O X r m) :
    ∃ F : Fin (2 ^ j) × Fin (2 ^ j) → Rg w × Mem w,
      M.run O f (setIn r (lookupCmd none)) m =
        (PMF.uniformOfFintype _).map (fun b => some ((F b).1, (F b).2,
          CLook4.LT (lay j T0 P sp) b)) ∧
      ∀ b, answer (F b).1 = none ∧ Rep j T0 P sp O X (F b).1 (F b).2 ∧ (F b).2 = m := by
  classical
  obtain ⟨⟨oP, oI, oF, oGh, oJ, oG⟩, hT, hD⟩ := hR
  have hone : wN w 1 ≠ Word.zero w := fun h => one_ne_zero' hw h
  set r1 := setIn r (lookupCmd none) with hr1
  have r10 : r1 0 = one w := by simp [r1, setIn, lookupCmd, one]
  have r12 : r1 2 = Word.zero w := by simp [r1, setIn, lookupCmd]
  have r1x : ∀ x : Fin (960 + 3), 3 ≤ x.val → r1 x = r x := by
    intro x hx; simp only [r1, setIn]; rw [dif_neg (by omega)]
  have hL1 : (lay j T0 P sp).T0 + 12 * 2 ^ (lay j T0 P sp).j ≤ (lay j T0 P sp).SCR := by simp only [lay]; rw [← hPj]; omega
  have hL2 : (lay j T0 P sp).SCR + 12 ≤ (lay j T0 P sp).S0 := by simp only [lay]; omega
  have hnS : CLook4.nS (lay j T0 P sp) = sp + 6 := rfl
  have hSL : CLook4.nS (lay j T0 P sp) < 2 ^ w := by rw [hnS]; exact hS
  have hP1 : r1 iP = Word.zero w := by rw [r1x iP (by decide)]; exact oP
  have hI1 : r1 iI = Word.zero w := by rw [r1x iI (by decide)]; exact oI
  have hF1 : r1 iF = Word.zero w := by rw [r1x iF (by decide)]; exact oF
  have ex := CLook4.lookup_none_run (lay j T0 P sp) hw h4 hSL M hM hjw hH O r1 m r10 r12 hP1 hI1 hF1 hL1 hL2 f
    (by rw [hnS]; omega)
  refine ⟨fun B => (CLook4.finL (CLook4.stC (lay j T0 P sp) (CLook4.r0Of (lay j T0 P sp) r1 B.1 B.2, m) (CLook4.nS (lay j T0 P sp))).1,
    (CLook4.stC (lay j T0 P sp) (CLook4.r0Of (lay j T0 P sp) r1 B.1 B.2, m) (CLook4.nS (lay j T0 P sp))).2), ?_, fun B => ?_⟩
  · rw [ex]
    dsimp only [lay]
    congr
  obtain ⟨g0, g1, g2, gP, gI, gF, gQ, gB0, gB1⟩ := CLook4.r0Of_spec (lay j T0 P sp) hjw r1 B.1 B.2 r10 hI1 hF1
  have hDj : CLook4.Disj (lay j T0 P sp) (CLook4.r0Of (lay j T0 P sp) r1 B.1 B.2) := CLook4.disj_of (lay j T0 P sp) hL1 hL2 _
    (by rw [gB0]; exact B.1.isLt) (by rw [gB1]; exact B.2.isLt)
  obtain ⟨-, -, -, hF01, hFiff, -, hmem⟩ := CLook4.invC (lay j T0 P sp) _ m hw hSL gP gI gF hDj
    (CLook4.nS (lay j T0 P sp)) le_rfl
  have hnoM : ∀ i, ¬ CLook4.Mi (lay j T0 P sp) (CLook4.r0Of (lay j T0 P sp) r1 B.1 B.2) m i := by
    rintro i ⟨-, -, hQ⟩
    rw [gQ, r12] at hQ; exact hone hQ.symm
  have hF : (CLook4.stC (lay j T0 P sp) (CLook4.r0Of (lay j T0 P sp) r1 B.1 B.2, m) (CLook4.nS (lay j T0 P sp))).1 iF ≠ one w := by
    intro h; obtain ⟨i, -, hMi⟩ := hFiff.mp h; exact hnoM i hMi
  have hm2 : (CLook4.stC (lay j T0 P sp) (CLook4.r0Of (lay j T0 P sp) r1 B.1 B.2, m) (CLook4.nS (lay j T0 P sp))).2 = m := by
    funext a; rw [hmem, if_neg]; rintro ⟨i, -, -, hMi⟩; exact hnoM i hMi
  dsimp only
  rw [hm2]
  refine ⟨?_, ⟨⟨by simp [CLook4.finL, iP, iI, iF], by simp [CLook4.finL, iP, iI, iF], by simp [CLook4.finL, iP, iI, iF],
    ?_, ?_, ?_⟩, hT, hD⟩, rfl⟩
  · have hfin0 : CLook4.finL (CLook4.stC (lay j T0 P sp) (CLook4.r0Of (lay j T0 P sp) r1 B.1 B.2, m) (CLook4.nS (lay j T0 P sp))).1 0 =
        Word.zero w := by
      have hF8 : (CLook4.stC (lay j T0 P sp) (CLook4.r0Of (lay j T0 P sp) r1 B.1 B.2, m) (CLook4.nS (lay j T0 P sp))).1 8 ≠ one w := hF
      simp [CLook4.finL, iP, iI, iF, hF8]
    unfold answer; rw [hfin0, if_neg (fun h => hone h.symm)]
  · rw [regs_keep (lay j T0 P sp) r1 m B.1 B.2 _ _ (Or.inl rfl), r1x _ (by decide)]; exact oGh
  · rw [regs_keep (lay j T0 P sp) r1 m B.1 B.2 _ _ (Or.inr (Or.inl rfl)), r1x _ (by decide)]; exact oJ
  · rw [regs_keep (lay j T0 P sp) r1 m B.1 B.2 _ _ (Or.inr (Or.inr rfl)), r1x _ (by decide)]; exact oG
end OblivRAMLib2.CkxLook
end
section
set_option autoImplicit false
namespace SmallX
open OblivRAM OblivHT OblivHT2 OblivRAMLib OblivRAMLib2 OblivRAMLib2.ScanHT2 OblivRAMLib.CExt
open OblivRAMLib.CkPlace OblivRAMLib2.CkxMach OblivRAMLib2.Embed3
variable {w n : ℕ}
def RepB (j T0 : ℕ) (O : Oracle w) (ℓ : Fin (3 * 2 ^ j) → Option (Fin n)) (X : Fin n → Elem w)
    (r : Rg w) (m : Mem w) : Prop :=
  ∃ σ : Equiv.Perm (Fin n), CkxLook.Rep j T0 (2 ^ j / 2) 0 O (X ∘ ⇑σ) r m ∧
    (∀ t : Fin (3 * 2 ^ j), m (T0 + 4 * t.val) = wN w 1 →
      ∃ i, ℓ t = some i ∧ (m (T0 + 4 * t.val + 3)).val = (σ.symm i).val) ∧
    (∀ t t' i, ℓ t = some i → ℓ t' = some i → t = t')
theorem unvisited_comp (X : Fin n → Elem w) (σ : Equiv.Perm (Fin n)) (Q : List (Option (Word w))) :
    unvisited (X ∘ ⇑σ) Q = unvisited X Q ∘ ⇑σ := by
  funext i; rfl
theorem distinct_of_comp (X : Fin n → Elem w) (σ : Equiv.Perm (Fin n)) (h : DistinctKeys (X ∘ ⇑σ)) :
    DistinctKeys X := by
  intro i i' k v v' hi hi'
  have := h (σ.symm i) (σ.symm i') k v v' (by simpa using hi) (by simpa using hi')
  simpa using this
theorem idealAnswer_comp (X : Fin n → Elem w) (σ : Equiv.Perm (Fin n)) (hD : DistinctKeys X)
    (k : Word w) : idealAnswer (X ∘ ⇑σ) (some k) = idealAnswer X (some k) := by
  classical
  have hex : (∃ i v, (X ∘ ⇑σ) i = some (k, v)) ↔ ∃ i v, X i = some (k, v) :=
    ⟨fun ⟨i, v, h⟩ => ⟨σ i, v, h⟩, fun ⟨i, v, h⟩ => ⟨σ.symm i, v, by simpa using h⟩⟩
  simp only [idealAnswer]
  by_cases h : ∃ i v, X i = some (k, v)
  · rw [dif_pos (hex.2 h), dif_pos h]
    congr 1
    have h1 := Classical.choose_spec (Classical.choose_spec (hex.2 h))
    have h2 := Classical.choose_spec (Classical.choose_spec h)
    have h1' : X (σ (Classical.choose (hex.2 h))) = _ := h1
    have := hD _ _ _ _ _ h1' h2
    rw [this, h2] at h1'
    simp only [Option.some.injEq, Prod.mk.injEq] at h1'
    exact h1'.2.symm
  · rw [dif_neg (fun h' => h (hex.1 h')), dif_neg h]
section look
variable (j T0 : ℕ) (hw : 2 ≤ w) (h4 : 4 < 2 ^ w) (hS : 0 + 6 < 2 ^ w) (hjw : j ≤ w)
  (hPj : 2 * (2 ^ j / 2) = 2 ^ j) (M : Machine w 960)
  (hM : ∀ r : Rg w, r 0 = one w → r 2 ≠ CLook4.four w → r 2 ≠ two w →
    M.step r = CLook4.lstep (CkxLook.lay j T0 (2 ^ j / 2) 0) r)
  (hH : ∀ r : Rg w, r 2 = CLook4.four w → M.step r = .halt) (f : ℕ) (hf : (0 + 6) * 4 + 3 < f)
include hw h4 hS hjw hPj hM hH hf
theorem repB_lookup (O : Oracle w) (ℓ : Fin (3 * 2 ^ j) → Option (Fin n)) (X : Fin n → Elem w)
    (r : Rg w) (m : Mem w) (k : Word w) (hR : RepB j T0 O ℓ X r m) :
    ∃ r' m', M.run O f (setIn r (lookupCmd (some k))) m =
        PMF.pure (some (r', m', CLook4.LT (CkxLook.lay j T0 (2 ^ j / 2) 0) (TwoChoice.hsh j O k))) ∧
      answer r' = idealAnswer X (some k) ∧ RepB j T0 O ℓ (unvisited X [some k]) r' m' := by
  obtain ⟨σ, hC, hInv, hinj⟩ := hR
  obtain ⟨r', m', hrun, hans, hC', hm'⟩ := CkxLook.lookup_specX j T0 (2 ^ j / 2) 0 hw h4 hS hjw hPj M
    hM hH f hf O (X ∘ ⇑σ) r m k hC
  have hone : wN w 1 ≠ Word.zero w := fun h => one_ne_zero' hw h
  refine ⟨r', m', hrun, ?_, σ, ?_, fun t ht => ?_, hinj⟩
  · rw [hans, idealAnswer_comp X σ (distinct_of_comp X σ hC.2.2)]
  · rw [← unvisited_comp]; exact hC'
  · have h0 : m (T0 + 4 * t.val) = wN w 1 := by
      rcases hm' (T0 + 4 * t.val) with e | ⟨e, -⟩
      · rw [← e]; exact ht
      · rw [e] at ht; exact absurd ht.symm hone
    have h3 : m' (T0 + 4 * t.val + 3) = m (T0 + 4 * t.val + 3) := by
      rcases hm' (T0 + 4 * t.val + 3) with e | ⟨-, z, hz⟩
      · exact e
      · omega
    rw [h3]; exact hInv t h0
theorem repB_lookupNone (O : Oracle w) (ℓ : Fin (3 * 2 ^ j) → Option (Fin n)) (X : Fin n → Elem w)
    (r : Rg w) (m : Mem w) (hR : RepB j T0 O ℓ X r m) :
    ∃ F : Fin (2 ^ j) × Fin (2 ^ j) → Rg w × Mem w,
      M.run O f (setIn r (lookupCmd none)) m =
        (PMF.uniformOfFintype _).map (fun b => some ((F b).1, (F b).2,
          CLook4.LT (CkxLook.lay j T0 (2 ^ j / 2) 0) b)) ∧
      ∀ b, answer (F b).1 = none ∧ RepB j T0 O ℓ X (F b).1 (F b).2 := by
  obtain ⟨σ, hC, hInv, hinj⟩ := hR
  obtain ⟨F, hrun, hF⟩ := CkxLook.lookupNone_specX j T0 (2 ^ j / 2) 0 hw h4 hS hjw hPj M hM hH f hf
    O (X ∘ ⇑σ) r m hC
  refine ⟨F, hrun, fun b => ⟨(hF b).1, σ, (hF b).2.1, ?_, hinj⟩⟩
  rw [(hF b).2.2]; exact hInv
end look
theorem repB_slot (j T0 : ℕ) (hw : 2 ≤ w) (O : Oracle w) (ℓ : Fin (3 * 2 ^ j) → Option (Fin n))
    (X : Fin n → Elem w) (r : Rg w) (m : Mem w) (hR : RepB j T0 O ℓ X r m)
    (hPj : 2 * (2 ^ j / 2) = 2 ^ j) (t : Fin (3 * 2 ^ j)) :
    decElem (fun c : Fin 3 => m (T0 + 4 * t.val + c.val)) = (ℓ t).bind X := by
  obtain ⟨σ, ⟨-, ⟨R1, R2, R3⟩, -⟩, hInv, hinj⟩ := hR
  have ht : t.val < 3 * (2 * (2 ^ j / 2)) + 3 + 0 := by rw [hPj]; omega
  unfold decElem
  by_cases hfl : m (T0 + 4 * t.val) = wN w 1
  · obtain ⟨i, hi, hidx⟩ := hInv t hfl
    obtain ⟨hlt, hX, -⟩ := R1 t.val ht hfl
    have e : (⟨(m (T0 + 4 * t.val + 3)).val, hlt⟩ : Fin n) = σ.symm i := Fin.ext hidx
    rw [e] at hX
    simp only [Function.comp_apply, Equiv.apply_symm_apply] at hX
    have h0 : m (T0 + 4 * t.val + (0 : Fin 3).val) = Word.ofNat w 1 := hfl
    rw [if_pos h0, hi, Option.bind_some, hX]
    rfl
  · have h0 : ¬ m (T0 + 4 * t.val + (0 : Fin 3).val) = Word.ofNat w 1 := hfl
    rw [if_neg h0]
    rcases hi : ℓ t with _ | i
    · rfl
    · simp only [Option.bind_some]
      by_contra hXi
      obtain ⟨z, hz, hzf, hzi⟩ := R3 (σ.symm i) (by simpa using Ne.symm hXi)
      have hz3 : z < 3 * 2 ^ j := by
        by_contra hz3
        obtain ⟨hh, -, hb⟩ := R1 z hz hzf
        rw [hPj] at hb hz; omega
      obtain ⟨i', hi', hidx'⟩ := hInv ⟨z, hz3⟩ hzf
      have : σ.symm i' = σ.symm i := Fin.ext (by rw [← hidx', hzi])
      have hii : i' = i := σ.symm.injective this
      rw [hii] at hi'
      have := hinj _ _ i hi' hi
      rw [← this] at hfl
      exact hfl hzf
end SmallX
end
section
set_option autoImplicit false
namespace SmallX.BM
open OblivRAM OblivRAMLib PerfORAM SmallX.EmbedR960 OblivRAMLib2 OblivHT OblivHT2
open SmallX.PLay SmallX.PLaw2 OblivRAMLib2.SecX OblivRAMLib.CkPeel OblivRAMLib.CExt Finset
open OblivCircuit (Circuit uprob Rec readRecs loadRecs)
variable {w : ℕ}
section rank
variable {n N : ℕ} (I : Fin n → Elem w) (P' : Fin n ↪ Fin N)
def scr (i : Fin n) : ℕ := if (I i).isSome then (P' i).val else N + i.val
theorem scr_inj : Function.Injective (scr I P') := by
  intro i i' h
  unfold scr at h
  split_ifs at h with h1 h2 h2
  · exact P'.injective (Fin.ext h)
  · have := (P' i).2; omega
  · have := (P' i').2; omega
  · exact Fin.ext (by omega)
noncomputable def rkI (i : Fin n) : ℕ := (univ.filter fun i' => scr I P' i' < scr I P' i).card
theorem rkI_lt (i : Fin n) : rkI I P' i < n := by
  unfold rkI
  calc (univ.filter fun i' => scr I P' i' < scr I P' i).card < (univ : Finset (Fin n)).card := by
        apply Finset.card_lt_card
        refine ⟨Finset.filter_subset _ _, fun h => ?_⟩
        have := h (Finset.mem_univ i)
        simp at this
    _ = n := by simp
theorem rkI_inj : Function.Injective (rkI I P') := by
  have key : ∀ i i', scr I P' i < scr I P' i' → rkI I P' i < rkI I P' i' := by
    intro i i' hlt
    unfold rkI
    apply Finset.card_lt_card
    refine ⟨fun x hx => ?_, fun h => ?_⟩
    · simp only [mem_filter, mem_univ, true_and] at hx ⊢; omega
    · have := h (show i ∈ univ.filter fun i'' => scr I P' i'' < scr I P' i' by simp [hlt])
      simp at this
  intro i i' h
  by_contra hne
  have hs : scr I P' i ≠ scr I P' i' := fun e => hne (scr_inj I P' e)
  rcases lt_or_gt_of_ne hs with h1 | h1
  · have := key _ _ h1; omega
  · have := key _ _ h1; omega
noncomputable def sgm : Equiv.Perm (Fin n) :=
  (Equiv.ofBijective (fun i => (⟨rkI I P' i, rkI_lt I P' i⟩ : Fin n))
    (Finite.injective_iff_bijective.1 fun i i' h => rkI_inj I P' (congrArg Fin.val h))).symm
theorem sgm_symm (i : Fin n) : ((sgm I P').symm i).val = rkI I P' i := by
  unfold sgm; rw [Equiv.symm_symm]; rfl
theorem rkI_real (i : Fin n) (hi : (I i).isSome = true) :
    rkI I P' i = (univ.filter fun i' => (I i').isSome = true ∧ P' i' < P' i).card := by
  unfold rkI
  congr 1
  ext i'
  simp only [mem_filter, mem_univ, true_and, scr, hi, if_true]
  by_cases h' : (I i').isSome = true
  · rw [if_pos h']; simp only [h', true_and, Fin.lt_def]
  · rw [if_neg h']
    have := (P' i).2
    constructor
    · intro h; omega
    · intro h; exact absurd h.1 h'
end rank
theorem cntF_eq (P : BP w) (m : Mem w) : ∀ p,
    cntF P m p = ((Finset.range p).filter fun q => m (P.Zb + 3 * q) = wd w 1).card
  | 0 => rfl
  | p + 1 => by
    rw [cntF, cntF_eq P m p, Finset.range_add_one, Finset.filter_insert]
    split_ifs with h
    · rw [Finset.card_insert_of_notMem (by simp)]
    · rfl
theorem encElem_flag (hw : 1 ≤ w) (x : Elem w) :
    encElem x 0 = Word.ofNat w 1 ↔ x.isSome = true := by
  rcases x with _ | ⟨k, v⟩
  · simp only [encElem, Option.isSome_none, Bool.false_eq_true, iff_false]
    exact fun h => one_ne_zero_w hw h.symm
  · simp [encElem]
theorem cnt_real (hw : 1 ≤ w) (P : BP w) (m : Mem w) {n : ℕ} (I : Fin n → Elem w)
    (P' : Fin n ↪ Fin (2 ^ P.K))
    (hm : ∀ q : Fin (2 ^ P.K), m (P.Zb + 3 * q.val) = encElem (Zof I P' q) 0) (i : Fin n) :
    cntF P m (P' i).val = (univ.filter fun i' => (I i').isSome = true ∧ P' i' < P' i).card := by
  rw [cntF_eq]
  symm
  apply Finset.card_bij (fun i' _ => (P' i').val)
  · intro i' hi'
    simp only [mem_filter, mem_univ, true_and] at hi'
    simp only [mem_filter, Finset.mem_range]
    refine ⟨hi'.2, ?_⟩
    rw [hm (P' i')]
    show encElem (Zof I P' (P' i')) 0 = Word.ofNat w 1
    rw [encElem_flag hw]
    unfold Zof; rw [Qinv_Q]; exact hi'.1
  · intro a _ b _ h
    exact P'.injective (Fin.ext h)
  · intro b hb
    simp only [mem_filter, Finset.mem_range] at hb
    have hbN : b < 2 ^ P.K := lt_trans hb.1 (P' i).2
    have h1 := hb.2
    rw [hm ⟨b, hbN⟩] at h1
    have h2 := (encElem_flag hw _).1 h1
    unfold Zof at h2
    rcases hq : Qinv P' ⟨b, hbN⟩ with _ | i''
    · rw [hq] at h2; simp at h2
    · rw [hq] at h2
      have hP := (Qinv_eq_some P' _ i'').1 hq
      refine ⟨i'', ?_, by rw [hP]⟩
      simp only [mem_filter, mem_univ, true_and]
      refine ⟨by simpa using h2, ?_⟩
      rw [Fin.lt_def, hP]; exact hb.1
end SmallX.BM
end
section
set_option autoImplicit false
namespace SmallX.BM
open OblivRAM OblivRAMLib PerfORAM SmallX.EmbedR960 OblivRAMLib2 OblivHT OblivHT2
open SmallX.PLay SmallX.PLaw2 OblivRAMLib2.SecX OblivRAMLib.CkPeel OblivRAMLib.CExt Finset
open OblivCircuit (Circuit uprob Rec readRecs loadRecs)
variable {w : ℕ}
theorem regOK_finR : CkxMach.RegOK (finR : Rg w) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> simp [finR, ScanHT2.iP, ScanHT2.iI, ScanHT2.iF,
    Embed3.iGh, Embed3.iJ, Embed3.iG]
section st
variable (hdist : OptShuffleAux.DistStmt) (P : BP w) {n : ℕ} (m₁ R : ℕ) (hL : BLay P n m₁)
  (O : Oracle w) (I : Fin n → Elem w)
  (hw : 1 ≤ w) (hKw : P.K < w)
  (hβ1 : 1 ≤ P.β) (hβK : P.β ≤ P.K + 1) (hbw : P.z * 8 * 2 ^ P.β ≤ w)
  (hKz : 2 ^ (P.K + 1) < 2 ^ P.z) (hZ8 : 8 ≤ 2 ^ P.z) (hjz : P.j ≤ P.z)
  (hmQ : ∀ Q : Fin n ↪ Fin (2 ^ P.K),
      OblivRAMLib.CkPeel.nAct (stR R (seqQ (SmallX.hvec (TwoChoice.hsh P.j O) I) Q)) ≤ m₁)
include hL hw hKw hβ1 hβK hbw hKz hZ8 hjz hmQ
omit hw hKw hβ1 hβK hbw hKz hZ8 hjz hmQ in
theorem m4_tab (ω : Equiv.Perm (Fin n) × Equiv.Perm (Fin (2 ^ P.K - n)) × (c0I hdist w n P.K).Tape)
    (ψ : Equiv.Perm (Fin (2 ^ P.K))) (t3 : (c0R hdist w m₁).Tape) (a : ℕ) (ha : P.T0 ≤ a) :
    m4Of hdist P m₁ R O (m1Of hdist P.K P.Zb (I ∘ ⇑ω.1) ω.2.2) ψ t3 a =
      m3Of P R O (m1Of hdist P.K P.Zb (I ∘ ⇑ω.1) ω.2.2) ψ a := by
  unfold m4Of
  exact writeRecs_apply_out _ _ _ _ (Or.inr (by have := hL.hT0; have := hL.hjK; have := hL.hS0; omega))
theorem rep_final (hD : DistinctKeys I) (hnL : n ≤ 3 * 2 ^ P.j) (hnw : n < 2 ^ w)
    (hj1 : 1 ≤ P.j)
    (ω : Equiv.Perm (Fin n) × Equiv.Perm (Fin (2 ^ P.K - n)) × (c0I hdist w n P.K).Tape)
    (ψ : Equiv.Perm (Fin (2 ^ P.K))) (t3 : (c0R hdist w m₁).Tape) (P' : Fin n ↪ Fin (2 ^ P.K))
    (hZ : Zout hdist P.K I (hN_of P m₁ hL) ω = Zof I P') :
    RepB P.j P.T0 O (layB m₁ R (SmallX.hvec (TwoChoice.hsh P.j O) I) (P'.trans ψ.symm.toEmbedding))
      (dropS (placedSet (stpB m₁ R (SmallX.hvec (TwoChoice.hsh P.j O) I) (P'.trans ψ.symm.toEmbedding))) I)
      finR (m4Of hdist P m₁ R O (m1Of hdist P.K P.Zb (I ∘ ⇑ω.1) ω.2.2) ψ t3) := by
  classical
  set F := TwoChoice.hsh P.j O
  set hv := SmallX.hvec F I
  set Q := P'.trans ψ.symm.toEmbedding
  set e := seqQ hv Q
  set ℓ := layB m₁ R hv Q
  set St := placedSet (stpB m₁ R hv Q)
  set X := dropS St I
  let m1 := m1Of hdist P.K P.Zb (I ∘ ⇑ω.1) ω.2.2
  set σ := sgm I P'
  have hS0 := hL.hS0; have hT0 := hL.hT0; have hZb := hL.hZb; have hHb := hL.hHb
  have hSB := hL.hSB; have hjK := hL.hjK
  have hone : Word.ofNat w 1 ≠ Word.zero w := one_ne_zero_w hw
  have hG : GoodE m₁ R e := ⟨hmQ Q, hjK⟩
  have hLay := layB_ok m₁ R hnL hv Q
  have heW : eW hdist P O I (hN_of P m₁ hL) ω ψ = e := by
    unfold eW; rw [hZ, eOf_Zof]
  have hcell : ∀ (t : Fin (3 * 2 ^ P.j)) (c : Fin 3),
      m4Of hdist P m₁ R O m1 ψ t3 (P.T0 + 4 * t.val + c.val) = encElem ((ℓ t).bind I) c := by
    intro t c
    have ht := t.2
    rw [m4_tab hdist P m₁ R hL O I ω ψ t3 _ (by omega)]
    have h := m3_rec hdist P m₁ R hL O I hw hKw hβ1 hβK hbw hKz hZ8 hjz hmQ ω.1 ω.2.1 ω.2.2 ψ
      ⟨t.val, by omega⟩ c
    have hphy : phy P t.val = P.T0 + 4 * t.val := by unfold phy; rw [if_pos (by omega)]
    simp only [hphy] at h
    rw [h]
    have hs := slot_tab I F m₁ R P' ψ (hmQ Q) hjK t
    rw [← hZ] at hs
    congr 2
  have hslot : ∀ (t : Fin (3 * 2 ^ P.j)) i, ℓ t = some i →
      natF (Dp hdist P m₁ R O I (hN_of P m₁ hL) ω ψ) (P' i).val = t.val := by
    intro t i hi
    have htab : tabG R e t = some (Q i) := by
      have : ℓ t = (tabG R e t).bind (Qinv Q) := by
        show layB m₁ R hv Q t = _
        unfold layB tabQ; rw [if_pos (hmQ Q)]
      rw [this] at hi
      exact (bindQ Q _ i).1 hi
    obtain ⟨hv1, -⟩ := tabG_of_Gm hG t (Q i) htab
    unfold natF; rw [dif_pos (P' i).2]
    unfold Dp
    rw [Equiv.Perm.mul_apply, heW]
    have : ψ⁻¹ (P' i) = Q i := by simp [Q]
    rw [this, hv1]
  have hidx : ∀ (t : Fin (3 * 2 ^ P.j)) i, ℓ t = some i →
      (m4Of hdist P m₁ R O m1 ψ t3 (P.T0 + 4 * t.val + 3)).val = rkI I P' i := by
    intro t i hi
    have ht := t.2
    have hreal : (I i).isSome = true := by
      have := (hLay.2.2.2 i).2 (Or.inl ⟨t, hi⟩)
      simpa [hv, SmallX.hvec] using this
    rw [m4_tab hdist P m₁ R hL O I ω ψ t3 _ (by omega)]
    have h3 := (m3_spec hdist P m₁ R hL O I hw hKw hβ1 hβK hbw hKz hZ8 hjz hmQ ω.1 ω.2.1 ω.2.2 ψ).2.2
      (P' i).val (P' i).2 (by rw [hslot t i hi]; omega)
    rw [hslot t i hi] at h3
    rw [h3]
    have hcnt := cnt_real hw P (m2F P O m1 R (3 * 2 ^ P.j) ψ) I P' (fun q => by
      rw [m2F_frame P O _ R _ ψ (hH_pos P m₁ hL) hβK _ (Or.inl (by have := q.2; omega))]
      have := z_canon hdist hw P.K P.Zb (hN_of P m₁ hL) (hNw_of P m₁ hL hw hKw) I ω.1 ω.2.1 ω.2.2 q 0
      simp only [Fin.val_zero, add_zero] at this
      refine this.trans ?_
      show encElem (Zout hdist P.K I (hN_of P m₁ hL) ω q) 0 = _
      rw [hZ]) i
    rw [hcnt, ← rkI_real I P' i hreal]
    unfold wd
    exact Nat.mod_eq_of_lt (lt_trans (rkI_lt I P' i) hnw)
  have hflag : ∀ (t : Fin (3 * 2 ^ P.j)), m4Of hdist P m₁ R O m1 ψ t3 (P.T0 + 4 * t.val) = wN w 1 →
      ∃ i k v, ℓ t = some i ∧ I i = some (k, v) ∧ i ∉ St := by
    intro t hf
    have h0 := hcell t 0
    simp only [Fin.val_zero, add_zero] at h0
    rw [h0] at hf
    have hs := (encElem_flag hw _).1 hf
    rcases hi : ℓ t with _ | i
    · rw [hi] at hs; simp at hs
    · rw [hi] at hs
      obtain ⟨⟨k, v⟩, hkv⟩ := Option.isSome_iff_exists.1 (by simpa using hs)
      refine ⟨i, k, v, rfl, by simpa using hkv, fun hSt => ?_⟩
      rw [mem_placedSet] at hSt
      obtain ⟨p, hp⟩ := hSt
      exact hLay.2.2.1 t p i hi hp
  have hscr : ∀ z, 3 * 2 ^ P.j ≤ z → z < 3 * 2 ^ P.j + 3 → m4Of hdist P m₁ R O m1 ψ t3 (P.T0 + 4 * z) = Word.zero w := by
    intro z hz1 hz2
    rw [m4_tab hdist P m₁ R hL O I ω ψ t3 _ (by omega)]
    rw [m3_low hdist P m₁ R hL O I hw hKw hβ1 hβK hbw hKz hZ8 hjz hmQ ω.1 ω.2.1 ω.2.2 ψ _
      (Or.inr (Or.inl ⟨by omega, by omega⟩))]
    exact m1_low hdist P m₁ hL _ _ _ (by omega) (Or.inl (by omega))
  have hPj : 2 * (2 ^ P.j / 2) = 2 ^ P.j := by
    have : 2 ^ P.j = 2 * 2 ^ (P.j - 1) := by rw [← pow_succ']; congr 1; omega
    rw [this]; omega
  have hσ : ∀ i, σ ⟨rkI I P' i, rkI_lt I P' i⟩ = i := by
    intro i
    have : (⟨rkI I P' i, rkI_lt I P' i⟩ : Fin n) = σ.symm i := Fin.ext (sgm_symm I P' i).symm
    rw [this, Equiv.apply_symm_apply]
  refine ⟨σ, ⟨regOK_finR, ⟨?_, ?_, ?_⟩, ?_⟩, ?_, hLay.1⟩
  ·
    intro z hz hf
    have hz3 : z < 3 * 2 ^ P.j := by
      by_contra hc
      rw [hscr z (by omega) (by rw [hPj] at hz; omega)] at hf
      exact hone hf.symm
    obtain ⟨i, k, v, hi, hIi, hnS⟩ := hflag ⟨z, hz3⟩ hf
    have hix := hidx ⟨z, hz3⟩ i hi
    refine ⟨by rw [hix]; exact rkI_lt I P' i, ?_, ?_⟩
    · have e1 : (⟨(m4Of hdist P m₁ R O m1 ψ t3 (P.T0 + 4 * z + 3)).val, by rw [hix]; exact rkI_lt I P' i⟩ : Fin n) =
          ⟨rkI I P' i, rkI_lt I P' i⟩ := Fin.ext hix
      rw [e1]
      simp only [Function.comp_apply, hσ]
      have c1 := hcell ⟨z, hz3⟩ 1
      have c2 := hcell ⟨z, hz3⟩ 2
      simp only [hi, Option.bind_some, hIi] at c1 c2
      show X i = _
      simp only [X, dropS, if_neg hnS, hIi]
      rw [show (1 : Fin 3).val = 1 from rfl] at c1
      rw [show (2 : Fin 3).val = 2 from rfl] at c2
      rw [c1, c2]; rfl
    · left
      refine ⟨by rw [hPj]; exact hz3, ?_⟩
      have e1 : (⟨(m4Of hdist P m₁ R O m1 ψ t3 (P.T0 + 4 * z + 3)).val, by rw [hix]; exact rkI_lt I P' i⟩ : Fin n) =
          ⟨rkI I P' i, rkI_lt I P' i⟩ := Fin.ext hix
      rw [e1]
      have hb : ∀ t' : Fin 2, CkGood.bOf P.j O (X ∘ ⇑σ) ⟨rkI I P' i, rkI_lt I P' i⟩ t' =
          bI hv i t' := by
        intro t'
        simp only [CkGood.bOf, Function.comp_apply, hσ, X, dropS, if_neg hnS, hIi, bI, hv,
          SmallX.hvec, Option.map_some, CuckooHT.keyOf]
        rfl
      rw [hb 0, hb 1]
      have htab : tabG R e ⟨z, hz3⟩ = some (Q i) := by
        have : ℓ ⟨z, hz3⟩ = (tabG R e ⟨z, hz3⟩).bind (Qinv Q) := by
          show layB m₁ R hv Q _ = _
          unfold layB tabQ; rw [if_pos (hmQ Q)]
        rw [this] at hi
        exact (bindQ Q _ i).1 hi
      have hp := (pick_spec _ (Q i) htab).1
      rw [← bq_Q hv Q i 0, ← bq_Q hv Q i 1]
      rcases hp with ⟨-, h⟩ | ⟨-, h⟩
      · left; exact h.symm
      · right; exact h.symm
  ·
    intro z z' hz hz' hf hf' he
    have hz3 : z < 3 * 2 ^ P.j := by
      by_contra hc
      rw [hscr z (by omega) (by rw [hPj] at hz; omega)] at hf
      exact hone hf.symm
    have hz3' : z' < 3 * 2 ^ P.j := by
      by_contra hc
      rw [hscr z' (by omega) (by rw [hPj] at hz'; omega)] at hf'
      exact hone hf'.symm
    obtain ⟨i, -, -, hi, -, -⟩ := hflag ⟨z, hz3⟩ hf
    obtain ⟨i', -, -, hi', -, -⟩ := hflag ⟨z', hz3'⟩ hf'
    have h1 := hidx ⟨z, hz3⟩ i hi
    have h2 := hidx ⟨z', hz3'⟩ i' hi'
    simp only at h1 h2
    rw [he] at h1
    have hii : i = i' := rkI_inj I P' (by rw [← h1, h2])
    rw [← hii] at hi'
    have := hLay.1 _ _ i hi hi'
    exact congrArg Fin.val this
  ·
    intro c hc
    set i := σ c
    have hXi : X i ≠ none := hc
    have hnS : i ∉ St := by
      intro h; apply hXi; simp [X, dropS, h]
    have hIi : (I i).isSome = true := by
      simp only [X, dropS, if_neg hnS] at hXi
      exact Option.isSome_iff_ne_none.2 hXi
    have hpl := (hLay.2.2.2 i).1 (by simpa [hv, SmallX.hvec] using hIi)
    rcases hpl with ⟨t, ht⟩ | ⟨p, hp⟩
    · refine ⟨t.val, by rw [hPj]; omega, ?_, ?_⟩
      · have h0 := hcell t 0
        simp only [Fin.val_zero, add_zero] at h0
        rw [h0, show ℓ t = some i from ht, Option.bind_some]
        exact (encElem_flag hw _).2 hIi
      · rw [hidx t i ht, ← sgm_symm I P' i]
        simp [i, σ]
    · exact absurd ((mem_placedSet _ i).2 ⟨p, hp⟩) hnS
  ·
    have hX : DistinctKeys X := dropS_distinct St I hD
    intro a b k v v' ha hb
    exact σ.injective (hX _ _ k v v' ha hb)
  ·
    intro t hf
    obtain ⟨i, -, -, hi, -, -⟩ := hflag t hf
    refine ⟨i, hi, ?_⟩
    rw [hidx t i hi, sgm_symm]
end st
end SmallX.BM
end
section
set_option autoImplicit false
namespace OblivRAMLib2.CkShrink
open OblivCircuit OptCompact OptCompactLib OblivRAMLib.CExt
open OblivRAMLib.CkPeel OblivRAMLib.CkLevel
variable {w : ℕ}
theorem runD_passC_append (gs hs : List (CG (Word w))) (mem : ℕ → Word w) :
    runD (passC (gs ++ hs)) mem = runD (passC hs) (runD (passC gs) mem) := by
  simp only [passC, List.map_append, seqC, List.flatten_append]; rw [runD_append]
def accG (a : ℕ) (src : ℕ → ℕ) (F : ℕ → Word w → Word w → Word w) (j : ℕ) : CG (Word w) :=
  ⟨a, [src j], fun old l => F j old (l.getD 0 gz)⟩
noncomputable def accC (a : ℕ) (src : ℕ → ℕ) (F : ℕ → Word w → Word w → Word w) (K : ℕ) :
    Circuit (Word w) := passC ((List.range K).map (accG a src F))
def accF (a : ℕ) (src : ℕ → ℕ) (F : ℕ → Word w → Word w → Word w) (mem : ℕ → Word w) :
    ℕ → Word w
  | 0 => mem a
  | j + 1 => F j (accF a src F mem j) (mem (src j))
theorem acc_spec (a : ℕ) (src : ℕ → ℕ) (F : ℕ → Word w → Word w → Word w)
    (mem : ℕ → Word w) : ∀ K, (∀ j < K, src j ≠ a) →
    runD (accC a src F K) mem a = accF a src F mem K ∧
      ∀ x, x ≠ a → runD (accC a src F K) mem x = mem x
  | 0, _ => ⟨rfl, fun _ _ => rfl⟩
  | K + 1, hsrc => by
    obtain ⟨h1, h2⟩ := acc_spec a src F mem K (fun j hj => hsrc j (by omega))
    unfold accC
    rw [List.range_succ, List.map_append, runD_passC_append, List.map_singleton,
      runD_passC_cons]
    have e0 : ∀ m : ℕ → Word w, runD (passC ([] : List (CG (Word w)))) m = m := fun m => rfl
    rw [e0, runD_cellC]
    unfold accC at h1 h2
    refine ⟨?_, fun x hx => ?_⟩
    · simp only [accG, Function.update_self, List.map_cons, List.map_nil, List.getD_cons_zero]
      rw [h1, h2 _ (hsrc K (by omega))]; rfl
    · simp only [accG]; rw [Function.update_of_ne hx, h2 x hx]
theorem cost_accC (a : ℕ) (src : ℕ → ℕ) (F : ℕ → Word w → Word w → Word w) (K : ℕ) :
    (accC a src F K).cost ≤ 2 * K := by
  have := cost_passC (W := Word w) ((List.range K).map (accG a src F)) (B := 2)
    (fun g hg => by obtain ⟨p, _, rfl⟩ := List.mem_map.1 hg; simp [accG])
  simp only [List.length_map, List.length_range] at this; unfold accC; linarith
theorem det_accC (a : ℕ) (src : ℕ → ℕ) (F : ℕ → Word w → Word w → Word w) (K : ℕ) :
    (accC a src F K).Deterministic := det_passC _
theorem arity_accC (a : ℕ) (src : ℕ → ℕ) (F : ℕ → Word w → Word w → Word w) (K : ℕ) :
    (accC a src F K).MaxArity 8 :=
  arity_passC _ (fun g hg => by obtain ⟨p, _, rfl⟩ := List.mem_map.1 hg; simp [accG])
def cntF : ℕ → Word w → Word w → Word w := fun j old v =>
  wN w ((if j = 0 then 0 else old.val) + (if v = wN w 1 then 1 else 0))
end OblivRAMLib2.CkShrink
end
section
set_option autoImplicit false
namespace OblivRAMLib2.CkShrink
open OblivCircuit OptCompact OptCompactLib OblivRAMLib.CExt
open OblivRAMLib.CkPeel OblivRAMLib.CkLevel
variable {w : ℕ}
def rkB (B : ℕ → Bool) (k : ℕ) : ℕ := ((Finset.range k).filter fun k' => B k' = true).card
end OblivRAMLib2.CkShrink
end
section
set_option autoImplicit false
namespace OblivRAMLib2.CkShrink
open OblivRAMLib2.SecXComb
theorem rkB_succ (B : ℕ → Bool) (k : ℕ) :
    rkB B (k + 1) = rkB B k + (if B k = true then 1 else 0) := by
  unfold rkB
  rw [Finset.card_filter, Finset.card_filter, Finset.sum_range_succ]
theorem count_take_succ (bs : List Bool) (k : ℕ) :
    (bs.take (k + 1)).count true = (bs.take k).count true + (if bs.getD k false = true then 1 else 0) := by
  rw [List.take_add_one, List.count_append]
  by_cases hk : k < bs.length
  · rw [List.getElem?_eq_getElem hk, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hk]
    simp only [Option.toList_some, Option.getD_some]
    cases bs[k] <;> simp
  · rw [List.getElem?_eq_none (by omega), List.getD_eq_getElem?_getD,
      List.getElem?_eq_none (by omega)]
    simp
theorem rkB_take (bs : List Bool) : ∀ k, rkB (fun k => bs.getD k false) k = (bs.take k).count true
  | 0 => by simp [rkB]
  | k + 1 => by rw [rkB_succ, count_take_succ, rkB_take bs k]
end OblivRAMLib2.CkShrink
end
section
set_option autoImplicit false
namespace SmallX.EX
open OblivRAM OblivRAMLib PerfORAM SmallX.EmbedR960 OblivRAMLib2 OblivHT OblivHT2
open OblivRAMLib.CExt OblivRAMLib2.SecXComb
open OblivCircuit (Circuit uprob Rec readRecs loadRecs)
variable {w : ℕ}
def markF (v : Word w) : Bool := decide (v = wN w 1)
noncomputable def c0D (hdist : OptShuffleAux.DistStmt) (w L : ℕ) : Circuit (Word w) :=
  if h : L < 2 ^ w then Classical.choose (hdist w 4 L (by norm_num) (markF (w := w)) h) else []
noncomputable def σD (hdist : OptShuffleAux.DistStmt) (w L : ℕ) :
    (Fin L → Bool) → (Fin L → Bool) → Equiv.Perm (Fin L) :=
  if h : L < 2 ^ w then
    Classical.choose (Classical.choose_spec (hdist w 4 L (by norm_num) (markF (w := w)) h)).2.2.2
  else fun _ _ => 1
theorem c0D_spec (hdist : OptShuffleAux.DistStmt) (L : ℕ) (h : L < 2 ^ w) :
    (c0D hdist w L).Deterministic ∧ (c0D hdist w L).MaxArity 8 ∧
      (c0D hdist w L).cost ≤ 2 ^ 1000 * 4 * L ∧
      ∀ (x : Fin L → Rec w 4) (A : Fin L → Bool),
        OptCompact.countMarked (fun r => markF (OptCompact.header (by norm_num : 0 < 4) r)) x =
          (Finset.univ.filter fun i => A i = true).card →
        ∀ t : (c0D hdist w L).Tape,
          readRecs w 4 L 0 ((c0D hdist w L).run t (OptCompact.loadRecsBits x A)) =
              x ∘ σD hdist w L (fun i => markF (OptCompact.header (by norm_num : 0 < 4) (x i))) A ∧
          OptCompact.IsDistribution (fun r => markF (OptCompact.header (by norm_num : 0 < 4) r)) x A
            (readRecs w 4 L 0 ((c0D hdist w L).run t (OptCompact.loadRecsBits x A))) := by
  have hs := Classical.choose_spec (hdist w 4 L (by norm_num) (markF (w := w)) h)
  have hσ := Classical.choose_spec hs.2.2.2
  unfold c0D σD; rw [dif_pos h, dif_pos h]
  exact ⟨hs.1, hs.2.1, hs.2.2.1, hσ⟩
def Ab (L : ℕ) (bits : List Bool) : Fin L → Bool := fun q => bits.getD q.val false
def xMk {L : ℕ} (mk : Fin L → Bool) : Fin L → Rec w 4 :=
  fun t _ => if mk t then wN w 1 else Word.zero w
theorem card_Ab (L : ℕ) (bits : List Bool) (hL : bits.length ≤ L) :
    (Finset.univ.filter fun i : Fin L => Ab L bits i = true).card = bits.count true := by
  have e := CkShrink.rkB_take bits L
  unfold CkShrink.rkB at e
  rw [List.take_of_length_le hL] at e
  rw [← e, Finset.card_filter, Finset.card_filter]
  exact Fin.sum_univ_eq_sum_range (fun i => if bits.getD i false = true then 1 else 0) L
theorem σD_marks (hdist : OptShuffleAux.DistStmt) (hw : 1 ≤ w) (L : ℕ) (h : L < 2 ^ w)
    (mk : Fin L → Bool) (A : Fin L → Bool)
    (hc : (Finset.univ.filter fun t => mk t = true).card = (Finset.univ.filter fun i => A i = true).card)
    (i : Fin L) : mk (σD hdist w L mk A i) = A i := by
  obtain ⟨hdet, -, -, hsp⟩ := c0D_spec hdist L h
  have : Nonempty (c0D hdist w L).Tape := PerfORAM.tapeNe _
  have hone : wN w 1 ≠ Word.zero w := SmallX.BM.one_ne_zero_w hw
  have hmk : (fun i => markF (OptCompact.header (by norm_num : 0 < 4) ((xMk (w := w) mk) i))) = mk := by
    funext t; unfold markF xMk OptCompact.header
    by_cases ht : mk t <;> simp [ht, hone.symm]
  have hcnt : OptCompact.countMarked (fun r => markF (OptCompact.header (by norm_num : 0 < 4) r))
      (xMk (w := w) mk) = (Finset.univ.filter fun i => A i = true).card := by
    unfold OptCompact.countMarked
    rw [← hc]
    congr 1
    ext t
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    rw [← congrFun hmk t]
  obtain ⟨h1, -, h2⟩ := hsp (xMk mk) A hcnt (Classical.arbitrary _)
  rw [hmk] at h1
  have := h2 i
  rw [h1] at this
  simpa [Function.comp_apply, ← congrFun hmk (σD hdist w L mk A i)] using this
noncomputable def thB (hdist : OptShuffleAux.DistStmt) (w : ℕ) {n L : ℕ} (mk : Fin L → Bool)
    (bits : List Bool) (p : Fin n) : Option (Fin L) :=
  if h : n ≤ L ∧ bits.getD p.val false = true then
    some (σD hdist w L mk (Ab L bits) (Fin.castLE h.1 p))
  else none
theorem getD_true_lt (bits : List Bool) (k : ℕ) (h : bits.getD k false = true) : k < bits.length := by
  by_contra hk
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none (by omega)] at h
  simp at h
theorem thB_ok (hdist : OptShuffleAux.DistStmt) (hw : 1 ≤ w) {n L : ℕ} (hL : L < 2 ^ w)
    (hnL : n ≤ L) : ThetaOK (n := n) (thB hdist w (n := n) (L := L)) := by
  intro mk bits ⟨hlen, hcount⟩
  have hc : (Finset.univ.filter fun t => mk t = true).card =
      (Finset.univ.filter fun i => Ab L bits i = true).card := by
    rw [card_Ab L bits (by omega), hcount]; rfl
  have key := σD_marks hdist hw L hL mk (Ab L bits) hc
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro p q t hp hq
    unfold thB at hp hq
    split_ifs at hp hq with h1 h2
    have := (Option.some.inj hp).trans (Option.some.inj hq).symm
    have := (σD hdist w L mk (Ab L bits)).injective this
    exact Fin.castLE_injective _ this
  · intro p
    unfold thB
    by_cases h : bits.getD p.val false = true
    · rw [dif_pos ⟨hnL, h⟩]; simp only [Option.isSome_some]; exact h.symm
    · rw [dif_neg (fun h' => h h'.2)]
      simp only [Option.isSome_none]
      cases hb : bits.getD p.val false
      · rfl
      · exact absurd hb h
  · intro p t hp
    unfold thB at hp
    split_ifs at hp with h
    rw [← Option.some.inj hp, key]
    exact h.2
  · intro t ht
    set i := (σD hdist w L mk (Ab L bits)).symm t
    have hA : Ab L bits i = true := by
      rw [← key i]; simp only [i, Equiv.apply_symm_apply]; exact ht
    have hi : i.val < n := hlen ▸ getD_true_lt bits i.val hA
    refine ⟨⟨i.val, hi⟩, ?_⟩
    unfold thB
    rw [dif_pos ⟨hnL, hA⟩]
    have : Fin.castLE hnL ⟨i.val, hi⟩ = i := Fin.ext rfl
    rw [this]; simp [i]
end SmallX.EX
end
section
set_option autoImplicit false
namespace OblivRAMLib2.CkxM
open OblivRAM OblivHT OblivRAMLib OblivRAMLib2.ScanHT2 OblivRAMLib2.Embed3 OblivRAMLib2.CkxMach
variable {w K : ℕ}
theorem run_prefix {M : Machine w K} {O : Oracle w} {r : Regs w K} {m : Mem w} {r' : Regs w K}
    {m' : Mem w} {t : Trace} {k : ℕ} (h : DetExec M O r m r' m' t k) :
    ∀ f, M.run O (f + k) r m =
      (M.run O f r' m').map (Option.map fun x => (x.1, x.2.1, t ++ x.2.2)) := by
  induction h with
  | refl r m =>
    intro f
    simp only [add_zero, List.nil_append]
    have : (Option.map fun x : Regs w K × Mem w × Trace => (x.1, x.2.1, x.2.2)) = id := by
      funext o; cases o <;> rfl
    rw [this, PMF.map_id]
  | @read r m a nx r' m' t k hs _ ih =>
    intro f
    rw [show f + (k + 1) = (f + k) + 1 by omega, Machine.run_succ_read M O _ _ _ hs, ih f,
      PMF.map_comp]
    congr 1; funext o; cases o <;> rfl
  | @write r m a v nx r' m' t k hs _ ih =>
    intro f
    rw [show f + (k + 1) = (f + k) + 1 by omega, Machine.run_succ_write M O _ _ _ hs, ih f,
      PMF.map_comp]
    congr 1; funext o; cases o <;> rfl
  | @skip r m hk nx r' m' t k hs _ ih =>
    intro f
    rw [show f + (k + 1) = (f + k) + 1 by omega, Machine.run_succ_skip M O _ _ _ hs, ih f]
  | @query r m x nx r' m' t k hs _ ih =>
    intro f
    rw [show f + (k + 1) = (f + k) + 1 by omega, Machine.run_succ_query M O _ _ _ hs, ih f]
def bitW (b : Bool) : Word w := OblivRAMLib.CExt.wN w (if b then 1 else 0)
def normL (r : Rg w) : Rg w := Function.update r 2 (one w)
end OblivRAMLib2.CkxM
end
section
set_option autoImplicit false
namespace OblivRAMLib2.CkxM
open OblivRAM OblivHT OblivRAMLib OblivRAMLib2.SecXComb OblivRAMLib2.ScanHT2 OblivRAMLib2.Embed3 OblivRAMLib2.CkxMach
variable {w : ℕ}
def wB (bA : ℕ) : Mem w → ℕ → List Bool → Mem w
  | mem, _, [] => mem
  | mem, k, b :: l => wB bA (Function.update mem (bA + k) (bitW b)) (k + 1) l
def sTr (bA k j : ℕ) : Trace := (List.range j).map (fun i => (true, bA + k + i))
theorem sTr_succ (bA k j : ℕ) : sTr bA k (j + 1) = (true, bA + k) :: sTr bA (k + 1) j := by
  simp only [sTr, List.range_succ_eq_map, List.map_cons, List.map_map, add_zero]
  congr 1; apply List.map_congr_left; intro i _; simp only [Function.comp_apply]; congr 1; omega
theorem uniform_bind_cast {α : Type*} {a b : ℕ} (h : a = b) {i1 : Nonempty (Fin a)} {i2 : Nonempty (Fin b)}
    (g : Fin a → PMF α) :
    (PMF.uniformOfFintype (Fin a)).bind g =
      (PMF.uniformOfFintype (Fin b)).bind (fun x => g (Fin.cast h.symm x)) := by
  subst h; rfl
end OblivRAMLib2.CkxM
end
section
set_option autoImplicit false
namespace OblivRAMLib2.CkxM
open OblivRAM OblivHT OblivRAMLib OblivRAMLib2.SecXComb OblivRAMLib2.ScanHT2 OblivRAMLib2.Embed3
open OblivRAMLib2.CkxMach OblivRAMLib.CkPeel OblivRAMLib.CkPlace OblivRAMLib.CExt
open OblivRAMLib2.CkShrink
variable {w : ℕ}
theorem wB_frame (bA : ℕ) : ∀ (bits : List Bool) (k : ℕ) (mem : Mem w) (x : ℕ),
    (x < bA + k ∨ bA + k + bits.length ≤ x) → wB bA mem k bits x = mem x
  | [], _, _, _, _ => rfl
  | b :: l, k, mem, x, hx => by
    simp only [wB]
    rw [wB_frame bA l (k + 1) _ x (by simp at hx; omega), Function.update_of_ne (by simp at hx; omega)]
theorem wB_at (bA : ℕ) : ∀ (bits : List Bool) (k : ℕ) (mem : Mem w) (i : ℕ), i < bits.length →
    wB bA mem k bits (bA + k + i) = bitW (bits.getD i false)
  | [], _, _, _, h => absurd h (by simp)
  | b :: l, k, mem, 0, _ => by
    simp only [wB]
    rw [wB_frame bA l (k + 1) _ _ (by omega), add_zero, Function.update_self]; rfl
  | b :: l, k, mem, i + 1, h => by
    simp only [wB]
    rw [show bA + k + (i + 1) = bA + (k + 1) + i by ring, wB_at bA l (k + 1) _ i (by simpa using h)]
    rfl
theorem vl_of_supp (m c : ℕ) (hc : c ≤ m) (bits : List Bool) (h : bits ∈ (seqSub m c).support) :
    VL m c bits := by
  by_contra hv
  have := seqSub_apply m c hc bits
  rw [if_neg hv] at this
  exact (PMF.mem_support_iff _ _).mp h this
end OblivRAMLib2.CkxM
end
section
set_option autoImplicit false
namespace SmallX.EX
open OblivRAM OblivRAMLib PerfORAM PerfORAM.Circ SmallX.PPlace SmallX.EmbedR960 OblivRAMLib2 OblivHT
open OblivRAMLib.CExt OblivRAMLib2.SecXComb
open OblivCircuit (Circuit uprob Rec readRecs loadRecs)
variable {w : ℕ}
theorem placeC_runG (c0 : Circuit (Word w)) (m B S Q : ℕ) (hB : c0.cost ≤ B)
    (hd : S + m ≤ Q ∨ Q + B ≤ S) (mem : ℕ → Word w)
    (hz : ∀ a, Q ≤ a → a < Q + B → mem a = OblivCircuit.Word.zero w) (t : (placeC c0 m B S Q hd).Tape) :
    Circuit.run (placeC c0 m B S Q hd) t mem = fun a =>
      if S ≤ a ∧ a < S + m then
        Circuit.run c0 (tapeOf c0 m B S Q hd t)
          (fun b => if b < m then mem (S + b) else OblivCircuit.Word.zero w) (a - S)
      else mem a := by
  classical
  have hinj := placeMap_inj m B S Q hd
  have hlt : ∀ g ∈ cmpC c0 m, ∀ i, g.addr i < m + B := by
    intro g hg i; have := cmpC_addr_lt c0 m g hg i; omega
  set c1 := renC (cmpC c0 m) (placeMap m B S Q) hinj
  have hrun : Circuit.run (placeC c0 m B S Q hd) t mem =
      Circuit.run (fillC Q B (OblivCircuit.Word.zero w)) (PerfORAM.Circ.tapeAppend c1 _ t).2
        (Circuit.run c1 (PerfORAM.Circ.tapeAppend c1 _ t).1 mem) :=
    PerfORAM.Circ.run_append c1 _ t mem
  rw [hrun, run_fillC]
  funext a
  by_cases hf : Q ≤ a ∧ a < Q + B
  · rw [if_pos hf, if_neg (by omega)]
    exact (hz a hf.1 hf.2).symm
  rw [if_neg hf]
  by_cases hA : S ≤ a ∧ a < S + m
  · rw [if_pos hA]
    obtain ⟨b, rfl⟩ : ∃ b, a = S + b := ⟨a - S, by omega⟩
    have hb : b < m := by omega
    have e1 := congrFun (run_renC_img (placeMap m B S Q) hinj (cmpC c0 m)
      (PerfORAM.Circ.tapeAppend _ _ t).1 mem) b
    have hpb : placeMap m B S Q b = S + b := by simp [placeMap, hb]
    simp only [hpb] at e1
    rw [e1, cmpC_spec c0 m (OblivCircuit.Word.zero w) _ _ (fun a h1 h2 => by
      apply hz
      · simp only [placeMap]; rw [if_neg (by omega), if_pos (by omega)]; omega
      · simp only [placeMap]; rw [if_neg (by omega), if_pos (by omega)]; omega) b hb]
    rw [show S + b - S = b by omega]
    unfold tapeOf
    congr 1
    funext b'
    by_cases h : b' < m
    · simp [placeMap, h]
    · simp [h]
  · rw [if_neg hA]
    apply run_untouched
    intro g hg i heq
    simp only [c1, renC, List.mem_map] at hg
    obtain ⟨g', hg', rfl⟩ := hg
    have := hlt g' hg' i
    revert heq
    show placeMap _ _ _ _ (g'.addr i) ≠ a
    unfold placeMap; split_ifs <;> omega
theorem runD_placeC (c0 : Circuit (Word w)) (hdet : c0.Deterministic) (m B S Q : ℕ)
    (hd : S + m ≤ Q ∨ Q + B ≤ S) : (placeC c0 m B S Q hd).Deterministic := by
  intro g hg
  rcases List.mem_append.1 hg with hg | hg
  · exact renC_det (renC_det hdet _ _) _ _ g hg
  · exact fillC_det _ _ _ g hg
def srcE (T0 a : ℕ) : ℕ := T0 + 4 * (a / 3) + a % 3
def cpE (n T0 : ℕ) : List OptShuffleAux.CP :=
  (List.range (3 * n)).filterMap fun a =>
    if h : srcE T0 a ≠ a then some ⟨(srcE T0 a, a), h⟩ else none
theorem mem_cpE (n T0 : ℕ) (hT : 3 * n ≤ T0) (p : OptShuffleAux.CP) :
    p ∈ cpE n T0 ↔ ∃ a, a < 3 * n ∧ p.1 = (srcE T0 a, a) := by
  unfold cpE
  rw [List.mem_filterMap]
  constructor
  · rintro ⟨a, ha, hp⟩
    split_ifs at hp with h
    · cases hp; exact ⟨a, List.mem_range.1 ha, rfl⟩
  · rintro ⟨a, ha, hp⟩
    refine ⟨a, List.mem_range.2 ha, ?_⟩
    rw [dif_pos (by unfold srcE; omega)]
    congr 1; exact Subtype.ext hp.symm
theorem cpE_safe (n T0 : ℕ) (hT : 3 * n ≤ T0) : OptShuffleAux.Safe (cpE n T0) := by
  have h1 : (cpE n T0).Pairwise (fun p q => p.1.2 < q.1.2) := by
    unfold cpE
    apply List.Pairwise.filterMap (R := fun a b => a < b)
    · intro a b hab x hx y hy
      split_ifs at hx hy with h1 h2
      cases hx; cases hy
      exact hab
    · exact List.pairwise_lt_range
  unfold OptShuffleAux.Safe
  refine h1.imp_of_mem ?_
  intro p q hp hq hpq
  obtain ⟨a, ha, hpa⟩ := (mem_cpE n T0 hT p).1 hp
  obtain ⟨b, hb, hqb⟩ := (mem_cpE n T0 hT q).1 hq
  rw [hpa, hqb] at hpq ⊢
  simp only [srcE] at hpq ⊢
  omega
noncomputable def cpEC (n T0 : ℕ) : Circuit (Word w) := OptShuffleAux.copyC (cpE n T0)
theorem cpEC_run (n T0 : ℕ) (hT : 3 * n ≤ T0) (t : (cpEC (w := w) n T0).Tape) (mem : ℕ → Word w) :
    Circuit.run (cpEC n T0) t mem = fun a => if a < 3 * n then mem (srcE T0 a) else mem a := by
  funext a
  split_ifs with h
  · have hp : (⟨(srcE T0 a, a), by unfold srcE; omega⟩ : OptShuffleAux.CP) ∈ cpE n T0 :=
      (mem_cpE n T0 hT _).2 ⟨a, h, rfl⟩
    exact OptShuffleAux.run_copyC_dst (W := Word w) (cpE n T0) (cpE_safe n T0 hT) t mem _ hp
  · apply OptShuffleAux.run_copyC_other
    intro p hp
    obtain ⟨b, hb, hpb⟩ := (mem_cpE n T0 hT p).1 hp
    rw [hpb]; simp only; omega
theorem cpEC_det (n T0 : ℕ) : (cpEC (w := w) n T0).Deterministic := OptShuffleAux.copyC_det _
noncomputable def cE1 (L T0 aC : ℕ) : Circuit (Word w) :=
  CkShrink.accC aC (fun t => T0 + 4 * t) CkShrink.cntF L
theorem acc_cnt (L T0 aC : ℕ) (hL : L < 2 ^ w) (mem : ℕ → Word w) :
    ∀ K, K + 1 ≤ L → (CkShrink.accF aC (fun t => T0 + 4 * t) CkShrink.cntF mem (K + 1)).val =
      ((Finset.range (K + 1)).filter fun t => mem (T0 + 4 * t) = wN w 1).card := by
  intro K
  induction K with
  | zero =>
    intro _
    simp only [CkShrink.accF, CkShrink.cntF, if_true, zero_add]
    rw [wN_val (by split_ifs <;> omega)]
    by_cases h : mem (T0 + 4 * 0) = wN w 1
    · rw [if_pos h]; simp only [mul_zero, add_zero] at h; simp [Finset.filter_singleton, h]
    · rw [if_neg h]; simp only [mul_zero, add_zero] at h; simp [Finset.filter_singleton, h]
  | succ K ih =>
    intro hK
    have ih' := ih (by omega)
    have e1 : CkShrink.accF aC (fun t => T0 + 4 * t) CkShrink.cntF mem (K + 1 + 1) =
        CkShrink.cntF (K + 1) (CkShrink.accF aC (fun t => T0 + 4 * t) CkShrink.cntF mem (K + 1))
          (mem (T0 + 4 * (K + 1))) := rfl
    rw [e1]
    simp only [CkShrink.cntF, if_neg (show K + 1 ≠ 0 by omega)]
    rw [ih', Finset.range_add_one (n := K + 1), Finset.filter_insert]
    have hle := Finset.card_le_card (Finset.filter_subset (fun t => mem (T0 + 4 * t) = wN w 1)
      (Finset.range (K + 1)))
    simp only [Finset.card_range] at hle
    by_cases h : mem (T0 + 4 * (K + 1)) = wN w 1
    · rw [if_pos h, if_pos h, Finset.card_insert_of_notMem (by simp), wN_val (by omega)]
    · rw [if_neg h, if_neg h, wN_val (by omega)]; simp
theorem cE1_spec (L T0 aC : ℕ) (hL : L < 2 ^ w) (hL1 : 1 ≤ L) (ha : ∀ t < L, T0 + 4 * t ≠ aC)
    (mem : ℕ → Word w) :
    (OptCompactLib.runD (cE1 L T0 aC) mem aC).val =
        (Finset.univ.filter fun t : Fin L => mem (T0 + 4 * t.val) = wN w 1).card ∧
      ∀ x, x ≠ aC → OptCompactLib.runD (cE1 L T0 aC) mem x = mem x := by
  obtain ⟨h1, h2⟩ := CkShrink.acc_spec aC (fun t => T0 + 4 * t) CkShrink.cntF mem L ha
  refine ⟨?_, h2⟩
  unfold cE1; rw [h1]
  obtain ⟨K, rfl⟩ : ∃ K, L = K + 1 := ⟨L - 1, by omega⟩
  rw [acc_cnt (K + 1) T0 aC hL mem K le_rfl, Finset.card_filter, Finset.card_filter]
  exact (Fin.sum_univ_eq_sum_range (fun i => if mem (T0 + 4 * i) = wN w 1 then 1 else 0) (K + 1)).symm
noncomputable def cE2 (hdist : OptShuffleAux.DistStmt) (n L T0 QW BW : ℕ) : Circuit (Word w) :=
  fillC QW BW (OblivCircuit.Word.zero w) ++ (fillC (T0 + 4 * L + n) (L - n) (OblivCircuit.Word.zero w) ++
    ((if hd : T0 + (4 * L + L) ≤ QW then PerfORAM.prune (placeC (c0D hdist w L) (4 * L + L) BW T0 QW (Or.inl hd))
      else []) ++ cpEC n T0))
theorem runD_prune : ∀ (c : Circuit (Word w)) (mem : ℕ → Word w),
    OptCompactLib.runD (PerfORAM.prune c) mem = OptCompactLib.runD c mem
  | [], _ => rfl
  | g :: c, mem => by
    by_cases hg : g.k = 0
    · have e : PerfORAM.prune (g :: c) = PerfORAM.prune c := by simp [PerfORAM.prune, hg]
      rw [e, runD_prune c mem]
      show _ = OptCompactLib.runD c (g.apply mem ⟨0, g.m_pos⟩)
      rw [PerfORAM.apply_k0 g hg]
    · have e : PerfORAM.prune (g :: c) = g :: PerfORAM.prune c := by simp [PerfORAM.prune, hg]
      rw [e]
      show OptCompactLib.runD (PerfORAM.prune c) _ = OptCompactLib.runD c _
      exact runD_prune c _
theorem det_app {c₁ c₂ : Circuit (Word w)} (h₁ : c₁.Deterministic) (h₂ : c₂.Deterministic) :
    (c₁ ++ c₂).Deterministic := by
  intro g hg
  rcases List.mem_append.1 hg with hg | hg
  · exact h₁ g hg
  · exact h₂ g hg
theorem cE2_det (hdist : OptShuffleAux.DistStmt) (n L T0 QW BW : ℕ) (hL : L < 2 ^ w) :
    (cE2 (w := w) hdist n L T0 QW BW).Deterministic := by
  unfold cE2
  refine det_app (fillC_det _ _ _) (det_app (fillC_det _ _ _) (det_app ?_ (cpEC_det _ _)))
  split_ifs
  · exact fun g hg => runD_placeC _ (c0D_spec hdist L hL).1 _ _ _ _ _ g (PerfORAM.mem_prune hg)
  · intro g hg; simp at hg
theorem runD_fill (lo len : ℕ) (mem : ℕ → Word w) :
    OptCompactLib.runD (fillC lo len (OblivCircuit.Word.zero w)) mem =
      fun a => if lo ≤ a ∧ a < lo + len then OblivCircuit.Word.zero w else mem a := by
  rw [← OptCompactLib.run_eq_runD _ (fillC_det _ _ _) (tapeNe _).some, run_fillC]
theorem wN_zero : wN w 0 = OblivCircuit.Word.zero w := Fin.ext (Nat.zero_mod _)
theorem cE2_out (hdist : OptShuffleAux.DistStmt) (n L T0 QW BW : ℕ) (hL : L < 2 ^ w)
    (hnL : n ≤ L) (hT : 3 * n ≤ T0) (hQ : T0 + (4 * L + L) ≤ QW) (hB : 2 ^ 1000 * 4 * L ≤ BW)
    (mem : ℕ → Word w) (bits : List Bool) (hlen : bits.length = n)
    (hbits : ∀ q, q < n → mem (T0 + 4 * L + q) = CkxM.bitW (bits.getD q false))
    (hc : (Finset.univ.filter fun t : Fin L => mem (T0 + 4 * t.val) = wN w 1).card = bits.count true)
    (p : Fin n) (c : ℕ) (hc3 : c < 3) :
    OptCompactLib.runD (cE2 hdist n L T0 QW BW) mem (3 * p.val + c) =
      mem (T0 + 4 * (σD hdist w L (fun t => markF (mem (T0 + 4 * t.val))) (Ab L bits)
        (Fin.castLE hnL p)).val + c) := by
  obtain ⟨hdet, -, hcost, hsp⟩ := c0D_spec hdist L hL
  unfold cE2
  rw [dif_pos hQ, OptCompactLib.runD_append, OptCompactLib.runD_append, OptCompactLib.runD_append,
    runD_fill, runD_fill, runD_prune]
  set m2 : ℕ → Word w := fun a => if T0 + 4 * L + n ≤ a ∧ a < T0 + 4 * L + n + (L - n) then
    OblivCircuit.Word.zero w else
    (if QW ≤ a ∧ a < QW + BW then OblivCircuit.Word.zero w else mem a) with hm2
  have hz : ∀ a, QW ≤ a → a < QW + BW → m2 a = OblivCircuit.Word.zero w := by
    intro a h1 h2; simp only [hm2]; rw [if_neg (by omega), if_pos ⟨h1, h2⟩]
  set t0 := (tapeNe (placeC (c0D hdist w L) (4 * L + L) BW T0 QW (Or.inl hQ))).some
  rw [← OptCompactLib.run_eq_runD _ (runD_placeC _ hdet _ _ _ _ _) t0,
    placeC_runG _ _ _ _ _ (by omega) _ m2 hz t0,
    ← OptCompactLib.run_eq_runD _ (cpEC_det _ _) (tapeNe _).some, cpEC_run n T0 hT]
  have hp := p.2
  simp only
  rw [if_pos (by omega)]
  have hsrc : srcE T0 (3 * p.val + c) = T0 + (4 * p.val + c) := by unfold srcE; omega
  rw [hsrc, if_pos (by omega), show T0 + (4 * p.val + c) - T0 = 4 * p.val + c by omega]
  set x := readRecs w 4 L T0 mem with hx
  set A := Ab L bits
  have hview : (fun b => if b < 4 * L + L then m2 (T0 + b) else OblivCircuit.Word.zero w) =
      OptCompact.loadRecsBits x A := by
    funext b
    unfold OptCompact.loadRecsBits
    by_cases hb1 : b < 4 * L
    · rw [if_pos (by omega), dif_neg (by omega)]
      simp only [hm2]
      rw [if_neg (by omega), if_neg (by omega)]
      unfold loadRecs
      rw [dif_pos hb1]
      simp only [hx, readRecs]
      congr 1; omega
    · by_cases hb2 : b < 4 * L + n
      · rw [if_pos (by omega), dif_pos ⟨by omega, by omega⟩]
        simp only [hm2]
        rw [if_neg (by omega), if_neg (by omega)]
        have := hbits (b - 4 * L) (by omega)
        rw [show T0 + 4 * L + (b - 4 * L) = T0 + b by omega] at this
        rw [this]
        simp only [A, Ab, CkxM.bitW]
        cases bits.getD (b - 4 * L) false
        · exact wN_zero
        · rfl
      · by_cases hb3 : b < 4 * L + L
        · rw [if_pos hb3, dif_pos ⟨by omega, by omega⟩]
          simp only [hm2]
          rw [if_pos ⟨by omega, by omega⟩]
          have hf : bits.getD (b - 4 * L) false = false := by
            cases h : bits.getD (b - 4 * L) false
            · rfl
            · exact absurd (getD_true_lt bits _ h) (by omega)
          simp only [A, Ab, hf]
          rfl
        · rw [if_neg hb3, dif_neg (by omega)]
          unfold loadRecs; rw [dif_neg (by omega)]
  rw [hview]
  have hmk : (fun i => markF (OptCompact.header (by norm_num : 0 < 4) (x i))) =
      fun t : Fin L => markF (mem (T0 + 4 * t.val)) := by
    funext t; simp [hx, readRecs, OptCompact.header]
  have hcnt : OptCompact.countMarked (fun r => markF (OptCompact.header (by norm_num : 0 < 4) r)) x =
      (Finset.univ.filter fun i => A i = true).card := by
    rw [card_Ab L bits (by omega), ← hc]
    unfold OptCompact.countMarked
    congr 1; ext t
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    rw [congrFun hmk t]; simp [markF]
  obtain ⟨h1, -⟩ := hsp x A hcnt (tapeOf _ _ _ _ _ _ t0)
  have e := congrFun (congrFun h1 (Fin.castLE hnL p)) ⟨c, by omega⟩
  simp only [readRecs, Function.comp_apply, zero_add, Fin.val_castLE] at e
  rw [e, hmk]
  simp only [hx, readRecs]
end SmallX.EX
end
section
set_option autoImplicit false
namespace SmallX.EX
open OblivRAM OblivRAMLib PerfORAM SmallX.EmbedR960 OblivRAMLib2 OblivHT
open OblivRAMLib.CExt OblivRAMLib2.SecXComb
open SmallX.BM (wd MB wrapC toPh finR)
variable {w : ℕ}
def sc : Fin (960 + 3) := 527
def sk : Fin (960 + 3) := 528
def sph : Fin (960 + 3) := 529
def sb : Fin (960 + 3) := 530
def zR7 : Rg w := fun i => if i = 0 then wd w 7 else Word.zero w
def cntOpB (aC : ℕ) (r : Rg w) : Op w 960 :=
  .read aC (fun v => Function.update (Function.update r 0 (wd w 9)) sc v)
def toB2B (r : Rg w) : Rg w := fun i =>
  if i = 0 then wd w 10 else if i = sc ∨ i = sb then Word.zero w else r i
def sampOpB (m bA : ℕ) (r : Rg w) : Op w 960 :=
  if hk : (r sk).val < m then
    if (r sph).val = 0 then
      .sample (m - (r sk).val) (by omega) (fun x =>
        Function.update (Function.update (Function.update r sb (CkxM.bitW (decide (x.val < (r sc).val))))
          sc (wd w ((r sc).val - (if x.val < (r sc).val then 1 else 0)))) sph (wd w 1))
    else .write (bA + (r sk).val) (r sb)
      (Function.update (Function.update r sk (wd w ((r sk).val + 1))) sph (Word.zero w))
  else .sample 1 Nat.one_pos (fun _ => toB2B r)
def exB (Ly : CLook4.Lay) (m aC bA : ℕ) (cE1 cE2 : Circ w) (r : Rg w) : Op w 960 :=
  if r 0 = ScanHT2.one w then
    (if r 2 = ScanHT2.two w then .sample 1 Nat.one_pos (fun _ => CkxM.normL r) else CLook4.lstep Ly r)
  else if r 0 = ScanHT2.two w then .sample 1 Nat.one_pos (fun _ => zR7)
  else if r 0 = wd w 7 then wrapC cE1 (toPh 8) r
  else if r 0 = wd w 8 then cntOpB aC r
  else if r 0 = wd w 9 then sampOpB m bA r
  else if r 0 = wd w 10 then wrapC cE2 (fun _ => finR) r
  else .halt
def MX (P : BM.BP w) (Ly : CLook4.Lay) (m aC bA : ℕ) (cE1 cE2 : Circ w) : Machine w 960 :=
  MB P (exB Ly m aC bA cE1 cE2)
section sel
variable (P : BM.BP w) (Ly : CLook4.Lay) (m aC bA : ℕ) (cE1 cE2 : Circ w) (hw : 4 ≤ w)
include hw
theorem p16 {a : ℕ} (ha : a < 16) : a < 2 ^ w :=
  lt_of_lt_of_le ha (by calc 16 = 2 ^ 4 := by norm_num
    _ ≤ 2 ^ w := Nat.pow_le_pow_right (by norm_num) hw)
theorem wdn {a b : ℕ} (ha : a < 16) (hb : b < 16) (h : a ≠ b) : wd w a ≠ wd w b :=
  ScanHT.ofNat_ne (p16 hw ha) (p16 hw hb) h
theorem zn {a : ℕ} (ha : 0 < a) (ha8 : a < 16) : Word.zero w ≠ wd w a := by
  rw [← BM.wd_zero]; exact wdn hw (by norm_num) ha8 (by omega)
theorem selB (r : Rg w) (h2 : r 2 ≠ CLook4.four w) {a : ℕ} (ha : a = 1 ∨ a = 2 ∨ 7 ≤ a ∧ a ≤ 10)
    (h0 : r 0 = wd w a) : (MX P Ly m aC bA cE1 cE2).step r = exB Ly m aC bA cE1 cE2 r := by
  have ha16 : a < 16 := by omega
  apply BM.sel_ex P _ r h2
  · rw [h0]; exact (zn hw (by omega) ha16).symm
  all_goals rw [h0]; exact wdn hw ha16 (by norm_num) (by omega)
theorem selX_L (r : Rg w) (h0 : r 0 = ScanHT2.one w) (h2 : r 2 ≠ CLook4.four w) (h2' : r 2 ≠ ScanHT2.two w) :
    (MX P Ly m aC bA cE1 cE2).step r = CLook4.lstep Ly r := by
  rw [selB P Ly m aC bA cE1 cE2 hw r h2 (a := 1) (by omega) h0]
  simp only [exB, h0, if_true, if_neg h2']
theorem selX_N (r : Rg w) (h0 : r 0 = ScanHT2.one w) (h2 : r 2 = ScanHT2.two w) :
    (MX P Ly m aC bA cE1 cE2).step r = .sample 1 Nat.one_pos (fun _ => CkxM.normL r) := by
  have e : r 2 ≠ CLook4.four w := by rw [h2]; exact wdn hw (a := 2) (b := 4) (by norm_num) (by norm_num) (by norm_num)
  rw [selB P Ly m aC bA cE1 cE2 hw r e (a := 1) (by omega) h0]
  simp only [exB, h0, if_true, h2]
theorem selX_E (r : Rg w) (h0 : r 0 = ScanHT2.two w) (h2 : r 2 ≠ CLook4.four w) :
    (MX P Ly m aC bA cE1 cE2).step r = .sample 1 Nat.one_pos (fun _ => zR7) := by
  rw [selB P Ly m aC bA cE1 cE2 hw r h2 (a := 2) (by omega) h0]
  have e1 : ScanHT2.two w ≠ ScanHT2.one w := wdn hw (a := 2) (b := 1) (by norm_num) (by norm_num) (by norm_num)
  simp only [exB, h0, if_neg e1, if_true]
theorem selX_7 (r : Rg w) (h0 : r 0 = wd w 7) (h2 : r 2 ≠ CLook4.four w) :
    (MX P Ly m aC bA cE1 cE2).step r = wrapC cE1 (toPh 8) r := by
  rw [selB P Ly m aC bA cE1 cE2 hw r h2 (a := 7) (by omega) h0]
  have e1 : wd w 7 ≠ ScanHT2.one w := wdn hw (a := 7) (b := 1) (by norm_num) (by norm_num) (by norm_num)
  have e2 : wd w 7 ≠ ScanHT2.two w := wdn hw (a := 7) (b := 2) (by norm_num) (by norm_num) (by norm_num)
  simp only [exB, h0, if_neg e1, if_neg e2, if_true]
theorem selX_8 (r : Rg w) (h0 : r 0 = wd w 8) (h2 : r 2 ≠ CLook4.four w) :
    (MX P Ly m aC bA cE1 cE2).step r = cntOpB aC r := by
  rw [selB P Ly m aC bA cE1 cE2 hw r h2 (a := 8) (by omega) h0]
  have e1 : wd w 8 ≠ ScanHT2.one w := wdn hw (a := 8) (b := 1) (by norm_num) (by norm_num) (by norm_num)
  have e2 : wd w 8 ≠ ScanHT2.two w := wdn hw (a := 8) (b := 2) (by norm_num) (by norm_num) (by norm_num)
  have e3 : wd w 8 ≠ wd w 7 := wdn hw (by norm_num) (by norm_num) (by norm_num)
  simp only [exB, h0, if_neg e1, if_neg e2, if_neg e3, if_true]
theorem selX_9 (r : Rg w) (h0 : r 0 = wd w 9) (h2 : r 2 ≠ CLook4.four w) :
    (MX P Ly m aC bA cE1 cE2).step r = sampOpB m bA r := by
  rw [selB P Ly m aC bA cE1 cE2 hw r h2 (a := 9) (by omega) h0]
  have e1 : wd w 9 ≠ ScanHT2.one w := wdn hw (a := 9) (b := 1) (by norm_num) (by norm_num) (by norm_num)
  have e2 : wd w 9 ≠ ScanHT2.two w := wdn hw (a := 9) (b := 2) (by norm_num) (by norm_num) (by norm_num)
  have e3 : wd w 9 ≠ wd w 7 := wdn hw (by norm_num) (by norm_num) (by norm_num)
  have e4 : wd w 9 ≠ wd w 8 := wdn hw (by norm_num) (by norm_num) (by norm_num)
  simp only [exB, h0, if_neg e1, if_neg e2, if_neg e3, if_neg e4, if_true]
theorem selX_10 (r : Rg w) (h0 : r 0 = wd w 10) (h2 : r 2 ≠ CLook4.four w) :
    (MX P Ly m aC bA cE1 cE2).step r = wrapC cE2 (fun _ => finR) r := by
  rw [selB P Ly m aC bA cE1 cE2 hw r h2 (a := 10) (by omega) h0]
  have e1 : wd w 10 ≠ ScanHT2.one w := wdn hw (a := 10) (b := 1) (by norm_num) (by norm_num) (by norm_num)
  have e2 : wd w 10 ≠ ScanHT2.two w := wdn hw (a := 10) (b := 2) (by norm_num) (by norm_num) (by norm_num)
  have e3 : wd w 10 ≠ wd w 7 := wdn hw (by norm_num) (by norm_num) (by norm_num)
  have e4 : wd w 10 ≠ wd w 8 := wdn hw (by norm_num) (by norm_num) (by norm_num)
  have e5 : wd w 10 ≠ wd w 9 := wdn hw (by norm_num) (by norm_num) (by norm_num)
  simp only [exB, h0, if_neg e1, if_neg e2, if_neg e3, if_neg e4, if_neg e5, if_true]
end sel
def sEB (m : ℕ) (r : Rg w) : Rg w := fun i =>
  if i = 0 then wd w 10 else if i = sc ∨ i = sb then Word.zero w else if i = sk then wd w m
  else if i = sph then Word.zero w else r i
theorem sEB_congr (m : ℕ) (r r' : Rg w) (h : ∀ i, i ≠ sk → i ≠ sph → i ≠ sc → i ≠ sb → r' i = r i) :
    sEB m r' = sEB m r := by
  funext i; simp only [sEB]
  by_cases a0 : i = 0; · simp [a0]
  by_cases a1 : i = sc ∨ i = sb; · simp [a0, a1]
  by_cases a2 : i = sk; · simp [a0, a1, a2]
  by_cases a3 : i = sph; · simp [a0, a1, a2, a3]
  simp only [a0, a1, a2, a3, if_false]
  push_neg at a1
  exact h i a2 a3 a1.1 a1.2
section samp
variable (P : BM.BP w) (Ly : CLook4.Lay) (m aC bA : ℕ) (cE1 cE2 : Circ w) (hw : 4 ≤ w)
include hw
theorem samp_loopB (hmw : m < 2 ^ w) (O : Oracle w) (f : ℕ) : ∀ (J k c : ℕ) (r : Rg w) (mem : Mem w),
    k + J = m → r 0 = wd w 9 → r 2 ≠ CLook4.four w → (r sk).val = k → (r sph).val = 0 →
    (r sc).val = c →
    (MX P Ly m aC bA cE1 cE2).run O (f + (2 * J + 1)) r mem =
      (seqSub J c).bind (fun bits => ((MX P Ly m aC bA cE1 cE2).run O f (sEB m r)
        (CkxM.wB bA mem k bits)).map (Option.map fun x => (x.1, x.2.1, CkxM.sTr bA k J ++ x.2.2))) := by
  intro J
  induction J with
  | zero =>
    intro k c r mem hkJ h0 h2 hk hph hc
    have hs : (MX P Ly m aC bA cE1 cE2).step r = .sample 1 Nat.one_pos (fun _ => toB2B r) := by
      rw [selX_9 P Ly m aC bA cE1 cE2 hw r h0 h2]; unfold sampOpB
      rw [dif_neg (by omega)]
    rw [show f + (2 * 0 + 1) = f + 1 by ring, Machine.run_succ_skip _ _ _ _ _ hs]
    have e : toB2B r = sEB m r := by
      funext i; simp only [toB2B, sEB]
      by_cases a0 : i = 0; · simp [a0]
      by_cases a1 : i = sc ∨ i = sb; · simp [a0, a1]
      by_cases a2 : i = sk
      · subst a2; simp only [a0, a1, if_false, if_true]; apply Fin.ext
        rw [hk, show (wd w m).val = m from ScanHT2.ofNat_val hmw]; omega
      by_cases a3 : i = sph
      · subst a3; simp only [a0, a1, a2, if_false, if_true]; exact Fin.ext hph
      simp only [a0, a1, a2, a3, if_false]
    rw [e]
    simp only [seqSub, PMF.pure_bind, CkxM.wB, CkxM.sTr, List.range_zero, List.map_nil,
      List.nil_append]
    have : (Option.map fun x : Rg w × Mem w × Trace => (x.1, x.2.1, x.2.2)) = id := by
      funext o; cases o <;> rfl
    rw [this, PMF.map_id]
  | succ J ih =>
    intro k c r mem hkJ h0 h2 hk hph hc
    have hk1 : k + 1 < 2 ^ w := by omega
    have hc2 : c < 2 ^ w := hc ▸ (r sc).isLt
    have v1 : (wd w 1).val = 1 := ScanHT2.ofNat_val (p16 hw (by norm_num))
    have hlt : (r sk).val < m := by omega
    have hs : (MX P Ly m aC bA cE1 cE2).step r = .sample (m - (r sk).val) (by omega)
        (fun x => Function.update (Function.update (Function.update r sb
          (CkxM.bitW (decide (x.val < (r sc).val)))) sc
          (wd w ((r sc).val - (if x.val < (r sc).val then 1 else 0)))) sph (wd w 1)) := by
      rw [selX_9 P Ly m aC bA cE1 cE2 hw r h0 h2]; unfold sampOpB
      rw [dif_pos hlt, if_pos hph]
    rw [show f + (2 * (J + 1) + 1) = (f + (2 * J + 2)) + 1 by ring,
      Machine.run_succ_sample _ _ _ _ _ hs]
    rw [CkxM.uniform_bind_cast (i2 := ⟨⟨0, Nat.succ_pos J⟩⟩) (show m - (r sk).val = J + 1 by omega)]
    simp only [seqSub, PMF.bind_bind]
    congr 1; funext x
    simp only [Fin.val_cast, hc]
    set b := decide (x.val < c)
    set c' := if x.val < c then c - 1 else c
    set r1 := Function.update (Function.update (Function.update r sb (CkxM.bitW b)) sc
      (wd w (c - (if x.val < c then 1 else 0)))) sph (wd w 1)
    set r2 := Function.update (Function.update r1 sk (wd w (k + 1))) sph (Word.zero w)
    have n0 : ∀ i : Fin (960 + 3), i.val < 3 → i ≠ sk ∧ i ≠ sph ∧ i ≠ sc ∧ i ≠ sb := by
      intro i hi; refine ⟨?_, ?_, ?_, ?_⟩ <;> intro e <;> subst e <;> simp [sk, sph, sc, sb] at hi
    have r1lo : ∀ i : Fin (960 + 3), i.val < 3 → r1 i = r i := by
      intro i hi; obtain ⟨_, b2, b3, b4⟩ := n0 i hi
      simp only [r1]; rw [Function.update_of_ne b2, Function.update_of_ne b3, Function.update_of_ne b4]
    have hs1 : (MX P Ly m aC bA cE1 cE2).step r1 = .write (bA + k) (CkxM.bitW b) r2 := by
      rw [selX_9 P Ly m aC bA cE1 cE2 hw r1 (by rw [r1lo 0 (by decide)]; exact h0)
        (by rw [r1lo 2 (by decide)]; exact h2)]
      unfold sampOpB
      have e1 : r1 sk = r sk := by simp [r1, sk, sph, sc, sb, Function.update_apply]
      have e2 : (r1 sph).val = 1 := by simp only [r1, Function.update_self]; exact v1
      have e3 : r1 sb = CkxM.bitW b := by simp [r1, sk, sph, sc, sb, Function.update_apply]
      have hlt1 : (r1 sk).val < m := by rw [e1]; exact hlt
      rw [dif_pos hlt1, if_neg (by omega), e3, e1, hk]
    rw [show f + (2 * J + 2) = (f + (2 * J + 1)) + 1 by ring, Machine.run_succ_write _ _ _ _ _ hs1]
    have hc' : (r2 sc).val = c' := by
      simp only [r2, r1, c', sk, sph, sc, sb, Function.update_apply]
      simp only [show (527 : Fin (960 + 3)) ≠ 528 by decide, show (527 : Fin (960 + 3)) ≠ 529 by decide,
        if_false, if_true]
      simp only [wd]; rw [ScanHT2.ofNat_val (by split_ifs <;> omega)]; split_ifs <;> rfl
    have := ih (k + 1) c' r2 (Function.update mem (bA + k) (CkxM.bitW b)) (by omega)
      (by rw [show r2 0 = r 0 by simp only [r2]; rw [Function.update_of_ne (by decide),
        Function.update_of_ne (by decide)]; exact r1lo 0 (by decide)]; exact h0)
      (by rw [show r2 2 = r 2 by simp only [r2]; rw [Function.update_of_ne (by decide),
        Function.update_of_ne (by decide)]; exact r1lo 2 (by decide)]; exact h2)
      (by simp only [r2]; rw [Function.update_of_ne (by decide), Function.update_self];
          exact ScanHT2.ofNat_val hk1)
      (by simp only [r2, Function.update_self]; rfl) hc'
    rw [this, sEB_congr m r r2 (by
      intro i a1 a2 a3 a4; simp only [r2, r1]
      rw [Function.update_of_ne a2, Function.update_of_ne a1, Function.update_of_ne a2,
        Function.update_of_ne a3, Function.update_of_ne a4])]
    rw [PMF.map_bind, PMF.bind_map]
    congr 1; funext bits
    simp only [Function.comp_apply, CkxM.wB, PMF.map_comp, CkxM.sTr_succ]
    congr 1; funext o; cases o <;> rfl
end samp
end SmallX.EX
end
section
set_option autoImplicit false
namespace SmallX.EX
open OblivRAM OblivRAMLib PerfORAM SmallX.EmbedR960 OblivRAMLib2 OblivHT
open OblivRAMLib.CExt OblivRAMLib2.SecXComb
open SmallX.BM (wd MB wrapC toPh finR)
variable {w : ℕ}
def r8 (c1 : Circ w) : Rg w := toPh 8 (setIdx zR7 c1.length)
def r9 (c1 : Circ w) (v : Word w) : Rg w := Function.update (Function.update (r8 c1) 0 (wd w 9)) sc v
def FX (c1 c2 : Circ w) (n f : ℕ) : ℕ :=
  (2 * OblivCircuit.Circuit.cost c1 + 2 * c1.length +
    ((((2 * OblivCircuit.Circuit.cost c2 + 2 * c2.length + (f + 1 + 1)) + (2 * n + 1)) + 1) + 1)) + 1
def teX (c1 c2 : Circ w) (n aC bA : ℕ) : Trace :=
  circTrace c1 ++ ((false, aC) :: (CkxM.sTr bA 0 n ++ circTrace c2))
theorem clean_zR7 : Clean (zR7 : Rg w) := by
  intro x hx; unfold zR7
  rw [if_neg]
  rintro rfl; unfold Scratch at hx; rcases hx with h | h | h
  · simp at h
  · exact absurd h (by decide)
  · exact absurd h (by decide)
theorem idx_zR7 : idx (zR7 : Rg w) = 0 := by
  unfold idx zR7; rw [if_neg (by decide), if_neg (by decide)]; simp [Word.zero]
theorem r8_at (c1 : Circ w) (i : Fin (960 + 3)) (h0 : i ≠ 0) (h1 : i ≠ iG) (h2 : i ≠ iGh) :
    r8 c1 i = Word.zero w := by
  unfold r8; rw [BM.toPh_low _ _ _ h0 h1 h2, setIdx_kept _ _ _ h1 h2]
  unfold zR7; rw [if_neg h0]
theorem clean_r8 (c1 : Circ w) : Clean (r8 c1) :=
  BM.clean_toPh (BM.clean_setIdx clean_zR7 _) 8
theorem extract_run (P : BM.BP w) (Ly : CLook4.Lay) (n aC bA : ℕ) (c1 c2 : Circ w) (hw : 4 ≤ w)
    (hnw : n < 2 ^ w) (hC1 : BM.CircOK c1) (hC2 : BM.CircOK c2) (hd1 : c1.Deterministic)
    (hd2 : c2.Deterministic) (O : Oracle w) (r : Rg w) (mem : Mem w) (f : ℕ) :
    (MX P Ly n aC bA c1 c2).run O (FX c1 c2 n f) (setIn r extractCmd) mem =
      (seqSub n (OptCompactLib.runD c1 mem aC).val).map (fun bits =>
        some (finR, OptCompactLib.runD c2 (CkxM.wB bA (OptCompactLib.runD c1 mem) 0 bits),
          teX c1 c2 n aC bA)) := by
  have h4 : 4 < 2 ^ w := lt_of_lt_of_le (by norm_num) (Nat.pow_le_pow_right (by norm_num) (by omega : 3 ≤ w))
  have hne : Word.zero w ≠ CLook4.four w := (CLook4.four_ne_zero h4).symm
  set r1 := setIn r (extractCmd (w := w))
  have r10 : r1 0 = ScanHT2.two w := by simp [r1, setIn, extractCmd, ScanHT2.two]
  have r12 : r1 2 = Word.zero w := by simp [r1, setIn, extractCmd]
  unfold FX
  rw [Machine.run_succ_skip _ _ _ _ _ (selX_E P Ly n aC bA c1 c2 hw r1 r10 (by rw [r12]; exact hne))]
  rw [BM.phaseC_run (MX P Ly n aC bA c1 c2) O c1 (toPh 8) (wd w 7) (fun r h0 h2 => selX_7 P Ly n aC bA c1 c2 hw r h0 h2)
    hC1.1 hC1.2.1 hC1.2.2.1 hC1.2.2.2 zR7 mem (by simp [zR7]) (by simp [zR7]; exact hne) clean_zR7
    idx_zR7]
  rw [RunD_det c1 mem _ (fun t => OptCompactLib.run_eq_runD c1 hd1 t mem), PMF.pure_bind]
  set m1 := OptCompactLib.runD c1 mem
  have e8 : toPh 8 (setIdx zR7 c1.length) = r8 c1 := rfl
  rw [e8]
  have r80 : r8 c1 0 = wd w 8 := BM.toPh_0 _ _
  have r82 : r8 c1 2 = Word.zero w := r8_at c1 2 (by decide) (by decide) (by decide)
  rw [Machine.run_succ_read _ _ _ _ _ (selX_8 P Ly n aC bA c1 c2 hw (r8 c1) r80 (by rw [r82]; exact hne))]
  rw [show Function.update (Function.update (r8 c1) 0 (wd w 9)) sc (m1 aC) = r9 c1 (m1 aC) from rfl]
  have r90 : r9 c1 (m1 aC) 0 = wd w 9 := by simp [r9, sc]
  have r92 : r9 c1 (m1 aC) 2 = Word.zero w := by simp [r9, sc, r82]
  have r9k : (r9 c1 (m1 aC) sk).val = 0 := by
    simp only [r9, sk, sc]
    rw [Function.update_of_ne (by decide), Function.update_of_ne (by decide),
      r8_at c1 _ (by decide) (by decide) (by decide)]; rfl
  have r9p : (r9 c1 (m1 aC) sph).val = 0 := by
    simp only [r9, sph, sc]
    rw [Function.update_of_ne (by decide), Function.update_of_ne (by decide),
      r8_at c1 _ (by decide) (by decide) (by decide)]; rfl
  have r9c : (r9 c1 (m1 aC) sc).val = (m1 aC).val := by simp [r9]
  rw [samp_loopB P Ly n aC bA c1 c2 hw hnw O _ n 0 (m1 aC).val (r9 c1 (m1 aC)) m1 (by omega) r90
    (by rw [r92]; exact hne) r9k r9p r9c]
  have hsk : ¬ Scratch sk := by unfold Scratch sk iR iJ; decide
  have hinner : ∀ m2 : Mem w, (MX P Ly n aC bA c1 c2).run O (2 * OblivCircuit.Circuit.cost c2 + 2 * c2.length + (f + 1 + 1))
      (sEB n (r9 c1 (m1 aC))) m2 = PMF.pure (some (finR, OptCompactLib.runD c2 m2, circTrace c2)) := by
    intro m2
    have e0 : sEB n (r9 c1 (m1 aC)) 0 = wd w 10 := by simp [sEB]
    have eo : ∀ i : Fin (960 + 3), i ≠ 0 → i ≠ sc → i ≠ sb → i ≠ sk → i ≠ sph →
        sEB n (r9 c1 (m1 aC)) i = r8 c1 i := by
      intro i a0 a1 a2 a3 a4
      simp only [sEB, r9, if_neg a0, if_neg (not_or.2 ⟨a1, a2⟩), if_neg a3, if_neg a4]
      rw [Function.update_of_ne a1, Function.update_of_ne a0]
    have e2 : sEB n (r9 c1 (m1 aC)) 2 = Word.zero w := by
      rw [eo 2 (by decide) (by decide) (by decide) (by decide) (by decide), r82]
    have hcl : Clean (sEB n (r9 c1 (m1 aC))) := by
      intro x hx
      by_cases a0 : x = 0
      · subst a0; exfalso; unfold Scratch at hx; rcases hx with h | h | h
        · simp at h
        · exact absurd h (by decide)
        · exact absurd h (by decide)
      by_cases a1 : x = sc
      · simp [sEB, a1, sc]
      by_cases a2 : x = sb
      · simp [sEB, a2, sb]
      by_cases a3 : x = sk
      · exact absurd (a3 ▸ hx) hsk
      by_cases a4 : x = sph
      · simp [sEB, a4, sk, sph, sc, sb]
      rw [eo x a0 a1 a2 a3 a4]; exact clean_r8 c1 x hx
    have hidx : idx (sEB n (r9 c1 (m1 aC))) = 0 := by
      have : idx (sEB n (r9 c1 (m1 aC))) = idx (r8 c1) := by
        unfold idx
        rw [eo iGh (by decide) (by decide) (by decide) (by decide) (by decide),
          eo iG (by decide) (by decide) (by decide) (by decide) (by decide)]
      rw [this]; exact BM.idx_toPh _ _
    rw [BM.phaseC_run (MX P Ly n aC bA c1 c2) O c2 (fun _ => finR) (wd w 10)
      (fun r h0 h2 => selX_10 P Ly n aC bA c1 c2 hw r h0 h2) hC2.1 hC2.2.1 hC2.2.2.1 hC2.2.2.2
      _ m2 e0 (by rw [e2]; exact hne) hcl hidx (f + 1)]
    rw [RunD_det c2 m2 _ (fun t => OptCompactLib.run_eq_runD c2 hd2 t m2), PMF.pure_bind]
    rw [Machine.run_succ_halt (MX P Ly n aC bA c1 c2) _ _ _ _ (BM.sel_H P _ finR (by simp [finR]))]
    simp [PMF.pure_map, prependOut]
  simp_rw [hinner]
  simp only [PMF.pure_map, Option.map_some, PMF.map_bind]
  rw [← PMF.bind_pure_comp]
  rfl
end SmallX.EX
end
section
set_option autoImplicit false
namespace SmallX.EX
open OblivRAM OblivRAMLib PerfORAM SmallX.EmbedR960 OblivRAMLib2 OblivHT
open OblivRAMLib.CExt OblivRAMLib2.SecXComb
variable {w n : ℕ}
theorem cntM_le_n {L : ℕ} (ℓ : Fin L → Option (Fin n)) (X : Fin n → Elem w)
    (hinj : ∀ t t' i, ℓ t = some i → ℓ t' = some i → t = t') : cntM (marks ℓ X) ≤ n := by
  classical
  rcases Nat.eq_zero_or_pos n with hn | hn
  · subst hn
    have : (Finset.univ.filter fun t => marks ℓ X t = true) = ∅ := by
      ext t; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty, iff_false]
      unfold marks; rcases ℓ t with _ | i
      · simp
      · exact i.elim0
    unfold cntM; rw [this]; rfl
  · unfold cntM
    have := Finset.card_le_card_of_injOn (fun t => (ℓ t).getD ⟨0, hn⟩)
      (s := Finset.univ.filter fun t => marks ℓ X t = true) (t := (Finset.univ : Finset (Fin n)))
      (fun _ _ => Finset.mem_coe.2 (Finset.mem_univ _)) (by
        intro a ha b hb hab
        simp only [Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_ofPred_eq] at ha hb
        unfold marks at ha hb
        rcases h1 : ℓ a with _ | i
        · rw [h1] at ha; simp at ha
        rcases h2 : ℓ b with _ | i'
        · rw [h2] at hb; simp at hb
        simp only [h1, h2, Option.getD_some] at hab
        subst hab
        exact hinj a b i h1 h2)
    simpa using this
section out
variable (hdist : OptShuffleAux.DistStmt) (j T0 QW BW : ℕ) (hw : 2 ≤ w) (hL : 3 * 2 ^ j < 2 ^ w)
  (hnL : n ≤ 3 * 2 ^ j) (hT : 3 * n ≤ T0) (hQ : T0 + (4 * (3 * 2 ^ j) + 3 * 2 ^ j) ≤ QW)
  (hB : 2 ^ 1000 * 4 * (3 * 2 ^ j) ≤ BW) (hPj : 2 * (2 ^ j / 2) = 2 ^ j)
include hw hL hnL hT hQ hB hPj
omit hL hnL hT hQ hB in
theorem flag_iff (O : Oracle w) (ℓ : Fin (3 * 2 ^ j) → Option (Fin n)) (X : Fin n → Elem w)
    (r : Rg w) (mem : Mem w) (hR : RepB j T0 O ℓ X r mem) (t : Fin (3 * 2 ^ j)) :
    markF (mem (T0 + 4 * t.val)) = marks ℓ X t := by
  have h := repB_slot j T0 hw O ℓ X r mem hR hPj t
  unfold marks markF
  rw [← h]
  unfold decElem
  simp only [Fin.val_zero, add_zero]
  by_cases hf : mem (T0 + 4 * t.val) = Word.ofNat w 1
  · rw [if_pos hf]; simp [hf, wN]
  · rw [if_neg hf]; simp [wN, hf]
theorem extract_out (O : Oracle w) (ℓ : Fin (3 * 2 ^ j) → Option (Fin n)) (X : Fin n → Elem w)
    (r : Rg w) (mem : Mem w) (hR : RepB j T0 O ℓ X r mem) :
    (OptCompactLib.runD (cE1 (3 * 2 ^ j) T0 QW) mem QW).val = cntM (marks ℓ X) ∧
    ∀ bits ∈ (seqSub n (cntM (marks ℓ X))).support,
      readArr n (OptCompactLib.runD (cE2 hdist n (3 * 2 ^ j) T0 QW BW)
        (CkxM.wB (T0 + 4 * (3 * 2 ^ j)) (OptCompactLib.runD (cE1 (3 * 2 ^ j) T0 QW) mem) 0 bits)) =
      outArr ℓ X (thB hdist w (marks ℓ X) bits) := by
  have hL1 : 1 ≤ 3 * 2 ^ j := by have := Nat.two_pow_pos j; omega
  obtain ⟨hc1, hc1o⟩ := cE1_spec (3 * 2 ^ j) T0 QW hL hL1 (fun t ht => by omega) mem
  set m1 := OptCompactLib.runD (cE1 (3 * 2 ^ j) T0 QW) mem
  have hfl := flag_iff j T0 hw hPj O ℓ X r mem hR
  have hcnt : (Finset.univ.filter fun t : Fin (3 * 2 ^ j) => mem (T0 + 4 * t.val) = wN w 1).card =
      cntM (marks ℓ X) := by
    unfold cntM; congr 1; ext t
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    rw [← hfl t]; simp [markF]
  refine ⟨hc1.trans hcnt, ?_⟩
  intro bits hbits
  obtain ⟨hlen, hcount⟩ := CkxM.vl_of_supp n _ (cntM_le_n ℓ X (by obtain ⟨_, _, _, h⟩ := hR; exact h)) bits hbits
  set bA := T0 + 4 * (3 * 2 ^ j) with hbA
  set m2 := CkxM.wB bA m1 0 bits with hm2d
  have hm2' : ∀ t : Fin (3 * 2 ^ j), ∀ c, c < 4 → m2 (T0 + 4 * t.val + c) = mem (T0 + 4 * t.val + c) := by
    intro t c hc; have := t.2
    rw [hm2d, CkxM.wB_frame bA bits 0 m1 _ (Or.inl (by omega)), hc1o _ (by omega)]
  have hm2 : ∀ t : Fin (3 * 2 ^ j), m2 (T0 + 4 * t.val) = mem (T0 + 4 * t.val) := fun t => by
    simpa using hm2' t 0 (by norm_num)
  have hbitsm : ∀ q, q < n → m2 (T0 + 4 * (3 * 2 ^ j) + q) = CkxM.bitW (bits.getD q false) := by
    intro q hq; have := CkxM.wB_at bA bits 0 m1 q (by omega); simpa using this
  have hcm : (Finset.univ.filter fun t : Fin (3 * 2 ^ j) => m2 (T0 + 4 * t.val) = wN w 1).card =
      bits.count true := by
    simp_rw [hm2]; rw [hcnt, hcount]
  have hmk : (fun t : Fin (3 * 2 ^ j) => markF (m2 (T0 + 4 * t.val))) = marks ℓ X :=
    funext fun t => by rw [hm2, hfl]
  funext p
  have ho := fun c hc => cE2_out hdist n (3 * 2 ^ j) T0 QW BW hL hnL hT hQ hB m2 bits hlen hbitsm hcm p c hc
  rw [hmk] at ho
  set σ := σD hdist w (3 * 2 ^ j) (marks ℓ X) (Ab (3 * 2 ^ j) bits) (Fin.castLE hnL p)
  have hread : readArr n (OptCompactLib.runD (cE2 hdist n (3 * 2 ^ j) T0 QW BW) m2) p = (ℓ σ).bind X := by
    unfold readArr
    rw [← repB_slot j T0 hw O ℓ X r mem hR hPj σ]
    congr 1; funext c
    rw [ho c.val c.2, hm2' σ c (by omega)]
  rw [hread]
  unfold outArr thB
  have hkey := σD_marks hdist (by omega) (3 * 2 ^ j) hL (marks ℓ X) (Ab _ bits)
    (by rw [card_Ab _ bits (by omega), hcount]; rfl) (Fin.castLE hnL p)
  by_cases hb : bits.getD p.val false = true
  · rw [dif_pos ⟨hnL, hb⟩]; rfl
  · rw [dif_neg (fun h => hb h.2)]
    simp only [Option.bind_none]
    have hm : marks ℓ X σ = false := by
      rw [hkey]; simp only [Ab, Fin.val_castLE]; simpa using hb
    unfold marks at hm
    cases h : (ℓ σ).bind X
    · rfl
    · rw [h] at hm; simp at hm
end out
end SmallX.EX
end
section
set_option autoImplicit false
namespace SmallX.EX
open OblivRAM OblivRAMLib PerfORAM SmallX.EmbedR960 OblivRAMLib2 OblivHT OblivHT2
open OblivRAMLib.CExt OblivRAMLib2.SecXComb SmallX.PLay SmallX.PLaw2
variable {w : ℕ}
noncomputable def MXP (hdist : OptShuffleAux.DistStmt) (P : BM.BP w) (n BW : ℕ) : Machine w 960 :=
  MX P (CkxLook.lay P.j P.T0 (2 ^ P.j / 2) 0) n (BM.qwOf P) (P.T0 + 4 * (3 * 2 ^ P.j))
    (cE1 (3 * 2 ^ P.j) P.T0 (BM.qwOf P)) (cE2 (w := w) hdist n (3 * 2 ^ P.j) P.T0 (BM.qwOf P) BW)
theorem FX_eq (c1 c2 : Circ w) (n f : ℕ) : FX c1 c2 n f = FX c1 c2 n 0 + f := by
  unfold FX; omega
theorem hmQ_of_good {n : ℕ} (P : BM.BP w) (s R : ℕ) (hR : 2 ^ P.K < 2 ^ R) (O : Oracle w)
    (I : Fin n → Elem w) (hG : CuckooHT.GoodC P.j s O I) :
    ∀ Q : Fin n ↪ Fin (2 ^ P.K),
      OblivRAMLib.CkPeel.nAct (stR R (seqQ (SmallX.hvec (TwoChoice.hsh P.j O) I) Q)) ≤
        min (2 * (s + 1)) n := by
  intro Q
  have h1 := nAct_le (SmallX.hvec (TwoChoice.hsh P.j O) I) Q s R hR (defOK_of_goodC s O I hG)
  have h2 := le_trans (nAct_le_reals R (seqQ (SmallX.hvec (TwoChoice.hsh P.j O) I) Q))
    (card_reals (SmallX.hvec (TwoChoice.hsh P.j O) I) Q)
  exact le_min (by omega) h2
section spec
theorem specB_MX (hdist : OptShuffleAux.DistStmt) (P : BM.BP w) (n s R BW f : ℕ)
  [instNeEmbEX6 : Nonempty (Fin n ↪ Fin (2 ^ P.K))]
  (hL : BM.BLay P n (min (2 * (s + 1)) n))
  (hw : 4 ≤ w) (hKw : P.K < w)
  (hβ1 : 1 ≤ P.β) (hβK : P.β ≤ P.K + 1) (hbw : P.z * 8 * 2 ^ P.β ≤ w)
  (hKz : 2 ^ (P.K + 1) < 2 ^ P.z) (hZ8 : 8 ≤ 2 ^ P.z) (hjz : P.j ≤ P.z)
  (hR : 2 ^ P.K < 2 ^ R) (hnL : n ≤ 3 * 2 ^ P.j) (hnw : n < 2 ^ w) (hj1 : 1 ≤ P.j) (hjw : P.j ≤ w)
  (hc1 : P.c1 = BM.c1C hdist n P.K P.Zb (BM.qwOf P) BW)
  (hc2 : P.c2 = BM.c2C P.z P.β P.K (P.Hb - 1) P.Hb R (3 * 2 ^ P.j))
  (hc3 : P.c3 = BM.c3C hdist (min (2 * (s + 1)) n) P.SB (BM.qwOf P) BW)
  (hB1 : (BM.c0I hdist w n P.K).cost ≤ BW) (hB3 : (BM.c0R hdist w (min (2 * (s + 1)) n)).cost ≤ BW)
  (hC1 : BM.CircOK P.c1) (hC2 : BM.CircOK P.c2) (hC3 : BM.CircOK P.c3)
  (hm₁w : min (2 * (s + 1)) n < 2 ^ w)
  (hBE : 2 ^ 1000 * 4 * (3 * 2 ^ P.j) ≤ BW)
  (hCE1 : BM.CircOK (cE1 (w := w) (3 * 2 ^ P.j) P.T0 (BM.qwOf P)))
  (hCE2 : BM.CircOK (cE2 (w := w) hdist n (3 * 2 ^ P.j) P.T0 (BM.qwOf P) BW))
  (hFX : FX (cE1 (w := w) (3 * 2 ^ P.j) P.T0 (BM.qwOf P)) (cE2 (w := w) hdist n (3 * 2 ^ P.j) P.T0 (BM.qwOf P) BW)
    n 0 ≤ BM.bF P f) :
    SpecB (MXP hdist P n BW) (BM.bF P f) P.j (min (2 * (s + 1)) n) (3 * 2 ^ P.j)
      (fun O k => TwoChoice.hsh P.j O k) (Fin n ↪ Fin (2 ^ P.K)) actE
      (layB (min (2 * (s + 1)) n) R) (stpB (min (2 * (s + 1)) n) R)
      ((PMF.uniformOfFintype (Equiv.Perm (Fin (2 ^ P.K)))).map (BM.TRd P)) (thB hdist w)
      (fun O ℓ X r m => RepB P.j P.T0 O ℓ X r m) (CuckooHT.GoodC P.j s)
      (teX (cE1 (w := w) (3 * 2 ^ P.j) P.T0 (BM.qwOf P)) (cE2 (w := w) hdist n (3 * 2 ^ P.j) P.T0 (BM.qwOf P) BW)
        n (BM.qwOf P) (P.T0 + 4 * (3 * 2 ^ P.j)))
      (CLook4.LT (CkxLook.lay P.j P.T0 (2 ^ P.j / 2) 0)) := by
  have hw1 : 1 ≤ w := by omega
  have hw2 : 2 ≤ w := by omega
  have hw3 : 3 ≤ w := by omega
  have h4 : 4 < 2 ^ w := lt_of_lt_of_le (by norm_num) (Nat.pow_le_pow_right (by norm_num) hw3)
  have hS6 : 0 + 6 < 2 ^ w := lt_of_lt_of_le (by norm_num) (Nat.pow_le_pow_right (by norm_num) hw3)
  have hPj : 2 * (2 ^ P.j / 2) = 2 ^ P.j := by
    have : 2 ^ P.j = 2 * 2 ^ (P.j - 1) := by rw [← pow_succ']; congr 1; omega
    rw [this]; omega
  have hjK := hL.hjK
  have hKpow : 2 ^ P.K < 2 ^ w := Nat.pow_lt_pow_right (by norm_num) hKw
  have hLw : 3 * 2 ^ P.j < 2 ^ w := by omega
  have hT : 3 * n ≤ P.T0 := by rw [hL.hT0, hL.hSB]; omega
  have hQ : P.T0 + (4 * (3 * 2 ^ P.j) + 3 * 2 ^ P.j) ≤ BM.qwOf P := by
    unfold BM.qwOf; rw [hL.hHb, hL.hZb, hL.hS0]; have := Nat.two_pow_pos (P.K + 1); omega
  set Ly := CkxLook.lay P.j P.T0 (2 ^ P.j / 2) 0
  set c1 := cE1 (w := w) (3 * 2 ^ P.j) P.T0 (BM.qwOf P)
  set c2 := cE2 hdist n (3 * 2 ^ P.j) P.T0 (BM.qwOf P) BW
  set M := MXP hdist P n BW
  have hM : ∀ r : Rg w, r 0 = ScanHT2.one w → r 2 ≠ CLook4.four w → r 2 ≠ ScanHT2.two w →
      M.step r = CLook4.lstep Ly r :=
    fun r h0 h2 h2' => selX_L P Ly n _ _ c1 c2 hw r h0 h2 h2'
  have hH : ∀ r : Rg w, r 2 = CLook4.four w → M.step r = .halt :=
    fun r h2 => BM.sel_H P _ r h2
  have hfuel : (0 + 6) * 4 + 3 + 1 < BM.bF P f := by
    have h2j : 2 ≤ 2 ^ P.j := by
      calc 2 = 2 ^ 1 := by norm_num
        _ ≤ 2 ^ P.j := Nat.pow_le_pow_right (by norm_num) hj1
    unfold BM.bF; omega
  refine ⟨fun hv l => layB_ok _ R hnL hv l, fun γ hv l => layB_equiv _ R γ hv l,
    thB_ok hdist hw1 hLw hnL, ?_, ?_, ?_, ?_⟩
  ·
    intro O I hD hG
    have hmQ := hmQ_of_good P s R hR O I hG
    exact BM.build_spec hdist P (min (2 * (s + 1)) n) R hL O I hw1 hKw hβ1 hβK hbw hKz hZ8 hjz hmQ
      (exB Ly n (BM.qwOf P) (P.T0 + 4 * (3 * 2 ^ P.j)) c1 c2) BW hw3 hnL hc1 hc2 hc3 hB1 hB3
      hC1 hC2 hC3 hm₁w f _ (fun ω ψ t3 P' hZ => BM.rep_final hdist P (min (2 * (s + 1)) n) R hL O I
        hw1 hKw hβ1 hβK hbw hKz hZ8 hjz hmQ hD hnL hnw hj1 ω ψ t3 P' hZ)
  ·
    intro O ℓ X r mem k c hc hR'
    rcases hc with rfl | rfl
    · exact repB_lookup P.j P.T0 hw2 h4 hS6 (by omega) hPj M hM hH _ (by omega) O ℓ X r mem k hR'
    · obtain ⟨r', m', h1, h2, h3⟩ := repB_lookup P.j P.T0 hw2 h4 hS6 (by omega) hPj M hM hH
        (BM.bF P f - 1) (by omega) O ℓ X r mem k hR'
      refine ⟨r', m', ?_, h2, h3⟩
      have hs : M.step (setIn r ![Word.ofNat w 1, k, Word.ofNat w 2]) =
          .sample 1 Nat.one_pos (fun _ => CkxM.normL (setIn r ![Word.ofNat w 1, k, Word.ofNat w 2])) :=
        selX_N P Ly n _ _ c1 c2 hw _ (by simp [setIn, ScanHT2.one]) (by simp [setIn, ScanHT2.two])
      have hn : CkxM.normL (setIn r ![Word.ofNat w 1, k, Word.ofNat w 2]) =
          setIn r (lookupCmd (some k)) := by
        funext i
        by_cases hi : i = 2
        · subst hi; simp [CkxM.normL, setIn, lookupCmd, ScanHT2.one]
        · simp only [CkxM.normL, Function.update_of_ne hi, setIn]
          split_ifs with h
          · have hv : (i : ℕ) ≠ 2 := fun e => hi (Fin.ext e)
            rcases (show (i : ℕ) = 0 ∨ (i : ℕ) = 1 by omega) with e | e
            · rw [show (⟨i, h⟩ : Fin 3) = 0 from Fin.ext e]; rfl
            · rw [show (⟨i, h⟩ : Fin 3) = 1 from Fin.ext e]; rfl
          · rfl
      rw [show BM.bF P f = (BM.bF P f - 1) + 1 by omega, Machine.run_succ_skip _ _ _ _ _ hs, hn]
      exact h1
  ·
    intro O ℓ X r mem hR'
    exact repB_lookupNone P.j P.T0 hw2 h4 hS6 (by omega) hPj M hM hH _ (by omega) O ℓ X r mem hR'
  ·
    intro O ℓ X r mem hR'
    obtain ⟨hcnt, hout⟩ := extract_out hdist P.j P.T0 (BM.qwOf P) BW hw2 hLw hnL hT hQ hBE hPj O ℓ X r
      mem hR'
    obtain ⟨f', hf'⟩ : ∃ f', BM.bF P f = FX c1 c2 n f' :=
      ⟨BM.bF P f - FX c1 c2 n 0, by rw [FX_eq c1 c2 n]; omega⟩
    refine ⟨fun bits => (BM.finR, OptCompactLib.runD c2
      (CkxM.wB (P.T0 + 4 * (3 * 2 ^ P.j)) (OptCompactLib.runD c1 mem) 0 bits)), ?_, hout⟩
    rw [hf']
    have := extract_run P Ly n (BM.qwOf P) (P.T0 + 4 * (3 * 2 ^ P.j)) c1 c2 hw hnw hCE1 hCE2
      (CkShrink.det_accC _ _ _ _) (cE2_det hdist n _ _ _ _ hLw) O r mem f'
    rw [hcnt] at this
    exact this
end spec
end SmallX.EX
end
section
set_option autoImplicit false
namespace OblivRAMLib2.CkxM
open OblivRAM OblivHT OblivHT2 OblivRAMLib
variable {w n : ℕ}
def LCmd (x : Fin 3 → Word w) : Prop :=
  x = lookupCmd none ∨ ∃ k c, (c = Word.ofNat w 1 ∨ c = Word.ofNat w 2) ∧ x = ![Word.ofNat w 1, k, c]
theorem lcmd_of {m₁ : ℕ} (S₁ : Fin m₁ → Elem w) (S₂ : Fin 0 → Elem w) (q : Option (Word w)) :
    LCmd (lookupCmdX S₁ S₂ q) := by
  cases q with
  | none => exact Or.inl rfl
  | some k =>
    obtain ⟨c, hc, h⟩ := SecX.lookupCmdX_some S₁ S₂ k
    exact Or.inr ⟨k, c, hc, h⟩
theorem lookupsX_support {m₁ : ℕ} (M : Machine w 960) (fuel : ℕ) (O : Oracle w)
    (a : OblivHT.Adversary w n) (S₁ : Fin m₁ → Elem w) (S₂ : Fin 0 → Elem w) (Lt Sp : ℕ)
    (Inv : Regs w 960 → Prop)
    (hL : ∀ r m x, LCmd x → Inv r → ∀ y ∈ (M.run O fuel (setIn r x) m).support,
      ∃ r' m' t, y = some (r', m', t) ∧ Inv r' ∧ t.length = Lt ∧ ∀ e ∈ t, e.2 < Sp) :
    ∀ T r m h, Inv r → ∀ y ∈ (realLookupsX M fuel O a S₁ S₂ T r m h).support,
      y = none ∨ ∃ r' m' L, y = some (r', m', h ++ L) ∧ Inv r' ∧
        ∀ p ∈ L, p.2.length = Lt ∧ ∀ e ∈ p.2, e.2 < Sp := by
  intro T
  induction T with
  | zero =>
    intro r m h hr y hy
    simp only [realLookupsX, PMF.support_pure, Set.mem_singleton_iff] at hy
    exact Or.inr ⟨r, m, [], by simp [hy], hr, by simp⟩
  | succ T ih =>
    intro r m h hr y hy
    simp only [realLookupsX, PMF.mem_support_bind_iff] at hy
    obtain ⟨z, hz, hy⟩ := hy
    obtain ⟨r1, m1, t1, rfl, hr1, ht1, hs1⟩ := hL r m _ (lcmd_of S₁ S₂ _) hr z hz
    rcases ih r1 m1 _ hr1 y hy with h0 | ⟨r', m', L, rfl, hr', hLt⟩
    · exact Or.inl h0
    · refine Or.inr ⟨r', m', (combAnswer S₁ S₂ (a.next h) (answer r1), t1) :: L, by simp, hr', ?_⟩
      intro p hp
      simp only [List.mem_cons] at hp
      rcases hp with rfl | hp
      · exact ⟨ht1, hs1⟩
      · exact hLt p hp
end OblivRAMLib2.CkxM
end
section
set_option autoImplicit false
namespace SmallX.CostG
open OblivRAM OblivHT OblivHT2 OblivRAMLib OblivRAMLib2
variable {w n : ℕ}
theorem htcostX_gen {m₁ : ℕ} (M : Machine w 960) (fuel : ℕ) (Cb Lt Ce Sp : ℕ)
    (Inv : Regs w 960 → Prop)
    (hB : ∀ (O : Oracle w) (J : Fin n → Elem w),
      ∀ y ∈ (M.run O fuel (setIn (fun _ => Word.zero w) buildCmd) (loadArr J)).support,
        ∃ r m' tb, y = some (r, m', tb) ∧ Inv r ∧ tb.length ≤ Cb ∧ ∀ e ∈ tb, e.2 < Sp)
    (hL : ∀ O r m x, CkxM.LCmd x → Inv r → ∀ y ∈ (M.run O fuel (setIn r x) m).support,
      ∃ r' m' t, y = some (r', m', t) ∧ Inv r' ∧ t.length = Lt ∧ ∀ e ∈ t, e.2 < Sp)
    (hE : ∀ (O : Oracle w) r m, Inv r → ∀ y ∈ (M.run O fuel (setIn r extractCmd) m).support,
      ∃ r' m' te, y = some (r', m', te) ∧ te.length ≤ Ce ∧ ∀ e ∈ te, e.2 < Sp) :
    HTCostX n m₁ 0 M fuel Cb Lt Ce Sp := by
  intro O a T π x hx
  simp only [realWithX, PMF.mem_support_bind_iff] at hx
  obtain ⟨y1, hy1, hx⟩ := hx
  obtain ⟨r1, m1, tb, rfl, hr1, htb, hsb⟩ := hB O _ y1 hy1
  simp only [PMF.mem_support_bind_iff] at hx
  obtain ⟨y, hy, hx⟩ := hx
  rcases CkxM.lookupsX_support M fuel O a _ _ Lt Sp Inv (fun r m x hx hr => hL O r m x hx hr) T r1 m1 []
    hr1 y hy with rfl | ⟨r2, m2, L, rfl, hr2, hLt⟩
  · simp at hx
  · simp only [PMF.support_map, Set.mem_image] at hx
    obtain ⟨z, hz, hzx⟩ := hx
    obtain ⟨r3, m3, te, rfl, hte, hse⟩ := hE O r2 m2 hr2 z hz
    simp only [Option.some.injEq] at hzx
    subst hzx
    try simp only [List.nil_append] at hLt
    refine ⟨by exact_mod_cast htb, fun p hp => ?_, by exact_mod_cast hte, ?_⟩
    · rw [(hLt p (by simpa using hp)).1]
    · intro e he'
      simp only [List.nil_append, List.mem_append, List.mem_flatMap] at he'
      rcases he' with (h | ⟨p, hp, h⟩) | h
      · exact hsb e h
      · exact (hLt p hp).2 e h
      · exact hse e h
end SmallX.CostG
end
section
set_option autoImplicit false
namespace SmallX.EX
open OblivRAM OblivRAMLib PerfORAM SmallX.EmbedR960 OblivRAMLib2 OblivHT
open OblivRAMLib.CExt OblivRAMLib2.SecXComb
variable {w : ℕ}
theorem extract_supp (P : BM.BP w) (Ly : CLook4.Lay) (n aC bA : ℕ) (c1 c2 : Circ w) (hw : 4 ≤ w)
    (hnw : n < 2 ^ w) (hC1 : BM.CircOK c1) (hC2 : BM.CircOK c2) (hd1 : c1.Deterministic)
    (hd2 : c2.Deterministic) (O : Oracle w) (r : Rg w) (mem : Mem w) (fuel : ℕ)
    (hf : FX c1 c2 n 0 ≤ fuel) :
    ∀ y ∈ ((MX P Ly n aC bA c1 c2).run O fuel (setIn r extractCmd) mem).support,
      ∃ r' m' te, y = some (r', m', te) ∧ te = teX c1 c2 n aC bA := by
  obtain ⟨f, rfl⟩ : ∃ f, fuel = FX c1 c2 n f := ⟨fuel - FX c1 c2 n 0, by rw [FX_eq c1 c2 n]; omega⟩
  intro y hy
  rw [extract_run P Ly n aC bA c1 c2 hw hnw hC1 hC2 hd1 hd2 O r mem f, PMF.support_map] at hy
  obtain ⟨bits, -, rfl⟩ := hy
  exact ⟨_, _, _, rfl, rfl⟩
theorem sTr_addr (bA m : ℕ) : ∀ e ∈ CkxM.sTr bA 0 m, e.2 < bA + m := by
  intro e he
  simp only [CkxM.sTr, List.mem_map, List.mem_range] at he
  obtain ⟨i, hi, rfl⟩ := he; simp; omega
theorem sTr_length (bA k m : ℕ) : (CkxM.sTr bA k m).length = m := by simp [CkxM.sTr]
theorem teX_length (c1 c2 : Circ w) (n aC bA : ℕ) :
    (teX c1 c2 n aC bA).length = (circTrace c1).length + 1 + n + (circTrace c2).length := by
  simp [teX, sTr_length]; omega
theorem teX_addr (c1 c2 : Circ w) (n aC bA Sp : ℕ) (h1 : ∀ e ∈ circTrace c1, e.2 < Sp)
    (h2 : ∀ e ∈ circTrace c2, e.2 < Sp) (ha : aC < Sp) (hb : bA + n ≤ Sp) :
    ∀ e ∈ teX c1 c2 n aC bA, e.2 < Sp := by
  intro e he
  simp only [teX, List.mem_append, List.mem_cons] at he
  rcases he with h | rfl | h | h
  · exact h1 e h
  · exact ha
  · have := sTr_addr bA n e h; omega
  · exact h2 e h
end SmallX.EX
end
section
set_option autoImplicit false
namespace SmallX.CB
open OblivRAM OblivRAMLib PerfORAM SmallX.EmbedR960 OblivRAMLib2 OblivHT OblivHT2
open SmallX.BM
variable {w : ℕ}
def AddrLt (c : Circ w) (B : ℕ) : Prop := ∀ g ∈ c, ∀ i, g.addr i < B
theorem trace_addr (c : Circ w) {B : ℕ} (h : AddrLt c B) : ∀ e ∈ circTrace c, e.2 < B := by
  intro e he
  simp only [circTrace, List.mem_flatMap, gateTrace, List.mem_append, List.mem_map,
    List.mem_range] at he
  obtain ⟨g, hg, (⟨i, hi, rfl⟩ | ⟨i, hi, rfl⟩)⟩ := he <;>
  · simp only [addrN, dif_pos hi]; exact h g hg _
theorem addr_append {c₁ c₂ : Circ w} {B : ℕ} (h₁ : AddrLt c₁ B) (h₂ : AddrLt c₂ B) :
    AddrLt (c₁ ++ c₂) B := by
  intro g hg i
  rcases List.mem_append.1 hg with hg | hg
  · exact h₁ g hg i
  · exact h₂ g hg i
theorem addr_mono {c : Circ w} {B B' : ℕ} (h : AddrLt c B) (hB : B ≤ B') : AddrLt c B' :=
  fun g hg i => lt_of_lt_of_le (h g hg i) hB
section tr
variable (P : BP w)
theorem hashTr_length (q : ℕ) : (hashTr P q).length = 4 * q := by
  simp [hashTr, hTr, List.length_flatMap]; ring
theorem hashTr_addr (q U : ℕ) (h1 : P.Zb + 3 * q ≤ U) (h2 : P.Hb + q ≤ U) :
    ∀ e ∈ hashTr P q, e.2 < U := by
  intro e he
  simp only [hashTr, List.mem_flatMap, List.mem_range, hTr, List.mem_cons, List.not_mem_nil,
    or_false] at he
  obtain ⟨p, hp, he⟩ := he
  have h1 : p / 2 ^ (P.β - 1) ≤ p := Nat.div_le_self _ _
  rcases he with rfl | rfl | rfl | rfl <;> simp only <;> omega
theorem rTr_length (p : ℕ) (m : Mem w) : (rTr P p m).length ≤ 8 := by
  unfold rTr; split_ifs <;> simp
theorem routeTr_length (mem : Mem w) (q : ℕ) : (routeTr P mem q).length ≤ 8 * q := by
  unfold routeTr
  induction q with
  | zero => simp
  | succ q ih =>
    rw [List.range_succ, List.flatMap_append, List.length_append]
    simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil]
    have := rTr_length P q (rSt P mem q).1
    omega
theorem routeTr_addr (mem : Mem w) (q : ℕ) (hS : P.T0 + 4 * P.S0 ≤ P.Zb)
    (hZH : P.Zb + 3 * q ≤ P.Hb)
    (U : ℕ) (h1 : P.Hb + q ≤ U) (h2 : P.SB + 3 * 2 ^ P.z ≤ U) :
    ∀ e ∈ routeTr P mem q, e.2 < U := by
  intro e he
  simp only [routeTr, List.mem_flatMap, List.mem_range] at he
  obtain ⟨p, hp, he⟩ := he
  have h1 : p / 2 ^ P.β ≤ p := Nat.div_le_self _ _
  have hd : dOf P (rSt P mem p).1 p < 2 ^ P.z := by unfold dOf slotOf; exact Pack.ent_lt _ _ _
  unfold rTr phy at he
  generalize dOf P (rSt P mem p).1 p = d at he hd
  simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at he
  rcases he with (rfl | rfl | rfl | rfl | rfl | rfl | rfl) | he
  rotate_left 7
  · split_ifs at he with h
    · simp only [List.mem_singleton] at he; subst he; simp only; omega
    · simp at he
  all_goals first | (simp only; omega) | (simp only; split_ifs <;> omega)
end tr
theorem build_cost (P : BP w) (ex : Rg w → Op w 960) (O : Oracle w) (mem0 : Mem w)
    (hw : 3 ≤ w) (hKw : 2 ^ P.K < 2 ^ w) (hbw : 2 * (P.z * 8) * 2 ^ (P.β - 1) ≤ w)
    (hZH : P.Zb + 3 * 2 ^ P.K ≤ P.Hb) (hjw : P.j ≤ w) (hzw : P.z ≤ w) (hβ : 1 ≤ P.β)
    (hS : P.T0 + 4 * P.S0 ≤ P.Zb)
    (h1 : CircOK P.c1) (h2 : CircOK P.c2) (h3 : CircOK P.c3)
    (hz : ∀ m1 ∈ (RunD P.c1 mem0).support, ∀ x, P.Hb ≤ x → (x - P.Hb) * 2 ^ (P.β - 1) < 2 ^ P.K →
      m1 x = Word.zero w) (f Sp : ℕ)
    (hA1 : AddrLt P.c1 Sp) (hA2 : AddrLt P.c2 Sp) (hA3 : AddrLt P.c3 Sp)
    (hSp1 : P.Hb + 2 ^ P.K ≤ Sp) (hSp2 : P.SB + 3 * 2 ^ P.z ≤ Sp) :
    ∀ y ∈ ((MB P ex).run O (bF P f) zR mem0).support,
      ∃ r m' tb, y = some (r, m', tb) ∧ CkxMach.RegOK r ∧
        tb.length ≤ 2 * OblivCircuit.Circuit.cost P.c1 + 2 * OblivCircuit.Circuit.cost P.c2 +
          2 * OblivCircuit.Circuit.cost P.c3 + 12 * 2 ^ P.K ∧ ∀ e ∈ tb, e.2 < Sp := by
  intro y hy
  rw [build_run P ex O mem0 hw hKw hbw hZH hjw hzw h1 h2 h3 hz f] at hy
  simp only [PMF.mem_support_bind_iff, PMF.support_map, Set.mem_image] at hy
  obtain ⟨m1, -, m2, -, m3, -, rfl⟩ := hy
  refine ⟨_, _, _, rfl, regOK_finR, ?_, ?_⟩
  · simp only [List.length_append, circTrace_length, hashTr_length]
    have := routeTr_length P m2 (2 ^ P.K)
    omega
  · intro e he
    simp only [List.mem_append] at he
    rcases he with h | h | h | h | h
    · exact trace_addr _ hA1 e h
    · exact hashTr_addr P _ Sp (by omega) (by omega) e h
    · exact trace_addr _ hA2 e h
    · exact routeTr_addr P m2 _ hS hZH Sp (by omega) hSp2 e h
    · exact trace_addr _ hA3 e h
end SmallX.CB
end
section
set_option autoImplicit false
namespace SmallX
open OblivRAM OblivHT OblivHT2 OblivRAMLib OblivRAMLib2.SecX OblivRAMLib2.SecXComb
open OblivRAMLib.ScanHT (unvisited_some)
variable {w n : ℕ}
def keyOf (I : Fin n → Elem w) (i : Fin n) : Word w := ((I i).map Prod.fst).getD (Word.zero w)
theorem keyOf_some (I : Fin n → Elem w) (i : Fin n) (k v : Word w) (h : I i = some (k, v)) :
    keyOf I i = k := by
  simp [keyOf, h]
section kperm
variable (I : Fin n → Elem w) (U : Finset (Fin n))
def KeyOK : Prop := (∀ i ∈ U, I i ≠ none) ∧ DistinctKeys I
theorem keyOK_inj {I : Fin n → Elem w} {U : Finset (Fin n)} (hU : KeyOK I U) :
    ∀ a b : {i // i ∈ U}, keyOf I a.1 = keyOf I b.1 → a = b := by
  intro a b h
  obtain ⟨⟨ka, va⟩, ha⟩ := Option.ne_none_iff_exists'.mp (hU.1 a.1 a.2)
  obtain ⟨⟨kb, vb⟩, hb⟩ := Option.ne_none_iff_exists'.mp (hU.1 b.1 b.2)
  rw [keyOf_some I _ _ _ ha, keyOf_some I _ _ _ hb] at h
  subst h
  exact Subtype.ext (hU.2 _ _ _ _ _ ha hb)
theorem gu_iff {U : Finset (Fin n)} (γ : GU U) (x : Fin n) : γ.1 x ∈ U ↔ x ∈ U := by
  constructor
  · intro h
    by_contra hx
    rw [γ.2 x hx] at h; exact hx h
  · exact gu_mem γ
noncomputable def kperm {I : Fin n → Elem w} {U : Finset (Fin n)} (hU : KeyOK I U) (γ : GU U) :
    Equiv.Perm (Word w) := by
  classical
  exact (γ.1.subtypePerm (p := fun i => i ∈ U) (gu_iff γ)).extendDomain
    (Equiv.ofInjective (fun u : {i // i ∈ U} => keyOf I u.1) (fun a b h => keyOK_inj hU a b h))
theorem kperm_key {I : Fin n → Elem w} {U : Finset (Fin n)} (hU : KeyOK I U) (γ : GU U)
    (i : Fin n) (hi : i ∈ U) : kperm hU γ (keyOf I i) = keyOf I (γ.1 i) := by
  classical
  unfold kperm
  have := Equiv.Perm.extendDomain_apply_image (γ.1.subtypePerm (p := fun i => i ∈ U) (gu_iff γ))
    (Equiv.ofInjective (fun u : {i // i ∈ U} => keyOf I u.1) (fun a b h => keyOK_inj hU a b h))
    ⟨i, hi⟩
  simp only [Equiv.ofInjective_apply, Equiv.Perm.subtypePerm_apply] at this
  exact this
theorem kperm_fix {I : Fin n → Elem w} {U : Finset (Fin n)} (hU : KeyOK I U) (γ : GU U)
    (k : Word w) (hk : ∀ i ∈ U, keyOf I i ≠ k) : kperm hU γ k = k := by
  classical
  unfold kperm
  apply Equiv.Perm.extendDomain_apply_not_subtype
  rintro ⟨u, hu⟩
  exact hk u.1 u.2 hu
theorem hvec_kperm {j : ℕ} {I : Fin n → Elem w} {U : Finset (Fin n)} (hU : KeyOK I U) (γ : GU U)
    (F : Word w → Bins j) : hvec (F ∘ kperm hU γ) I = hvec F I ∘ γ.1 := by
  funext i
  simp only [hvec, Function.comp]
  by_cases hi : i ∈ U
  · obtain ⟨⟨k, v⟩, hkv⟩ := Option.ne_none_iff_exists'.mp (hU.1 i hi)
    obtain ⟨⟨k', v'⟩, hkv'⟩ := Option.ne_none_iff_exists'.mp (hU.1 _ (gu_mem γ hi))
    rw [hkv, hkv']
    simp only [Option.map_some]
    have := kperm_key hU γ i hi
    rw [keyOf_some I _ _ _ hkv, keyOf_some I _ _ _ hkv'] at this
    rw [this]
  · rw [γ.2 i hi]
    rcases hIi : I i with _ | ⟨k, v⟩
    · rfl
    · simp only [Option.map_some]
      rw [kperm_fix hU γ k (fun u hu hku => ?_)]
      obtain ⟨⟨k', v'⟩, hkv'⟩ := Option.ne_none_iff_exists'.mp (hU.1 u hu)
      rw [keyOf_some I _ _ _ hkv'] at hku
      subst hku
      exact hi (hU.2 _ _ _ _ _ hkv' hIi ▸ hu)
end kperm
noncomputable def tabX {m₁ : ℕ} (I : Fin n → Elem w) (Q : List (Option (Word w)))
    (s : Fin m₁ → Option (Fin n)) : Fin n → Elem w :=
  unvisited (dropS (placedSet s) I) Q
def Uset (X : Fin n → Elem w) : Finset (Fin n) := Finset.univ.filter fun i => (X i).isSome
theorem mem_Uset (X : Fin n → Elem w) (i : Fin n) : i ∈ Uset X ↔ (X i).isSome := by
  simp [Uset]
theorem tabX_some {m₁ : ℕ} (I : Fin n → Elem w) (Q : List (Option (Word w)))
    (s : Fin m₁ → Option (Fin n)) (i : Fin n) (k v : Word w) :
    tabX I Q s i = some (k, v) ↔ I i = some (k, v) ∧ ¬ Placed s i ∧ some k ∉ Q := by
  unfold tabX
  rw [unvisited_some]
  unfold dropS
  by_cases h : Placed s i
  · have h' : i ∈ placedSet s := (mem_placedSet s i).mpr h
    simp [h', h]
  · have h' : i ∉ placedSet s := fun e => h ((mem_placedSet s i).mp e)
    simp [h', h]
theorem uset_tab {m₁ : ℕ} (I : Fin n → Elem w) (Q : List (Option (Word w)))
    (s : Fin m₁ → Option (Fin n)) (i : Fin n) :
    i ∈ Uset (tabX I Q s) ↔ (I i).isSome ∧ ¬ Placed s i ∧ some (keyOf I i) ∉ Q := by
  rw [mem_Uset]
  constructor
  · intro h
    obtain ⟨⟨k, v⟩, hkv⟩ := Option.isSome_iff_exists.mp h
    obtain ⟨h1, h2, h3⟩ := (tabX_some I Q s i k v).mp hkv
    rw [keyOf_some I i k v h1]
    exact ⟨by simp [h1], h2, h3⟩
  · rintro ⟨h1, h2, h3⟩
    obtain ⟨⟨k, v⟩, hkv⟩ := Option.isSome_iff_exists.mp h1
    rw [keyOf_some I i k v hkv] at h3
    rw [(tabX_some I Q s i k v).mpr ⟨hkv, h2, h3⟩]; rfl
theorem keyOK_U {m₁ : ℕ} (I : Fin n → Elem w) (hI : DistinctKeys I) (Q : List (Option (Word w)))
    (s : Fin m₁ → Option (Fin n)) : KeyOK I (Uset (tabX I Q s)) :=
  ⟨fun i hi => by
    have := ((uset_tab I Q s i).mp hi).1
    intro h; rw [h] at this; simp at this, hI⟩
theorem key_notQ {m₁ : ℕ} (I : Fin n → Elem w) (Q : List (Option (Word w)))
    (s : Fin m₁ → Option (Fin n)) (d : Word w) (hd : some d ∈ Q) :
    ∀ i ∈ Uset (tabX I Q s), keyOf I i ≠ d := by
  intro i hi he
  exact ((uset_tab I Q s i).mp hi).2.2 (he ▸ hd)
theorem tabX_none_aux (X : Fin n → Elem w) (q : Fin n) (hq : q ∉ Uset X) : X q = none := by
  rw [mem_Uset] at hq; simpa using hq
theorem relab_fix {m₁ : ℕ} (U : Finset (Fin n)) (γ : GU U) (s : Fin m₁ → Option (Fin n))
    (hs : ∀ p i, s p = some i → i ∉ U) : relab γ.1 s = s := by
  funext p
  simp only [relab, Function.comp]
  cases hp : s p with
  | none => rfl
  | some i =>
    have hfix := γ.2 i (hs p i hp)
    simp only [Option.map_some, Option.some.injEq]
    conv_lhs => rw [← hfix]
    simp
theorem ofFn_getD (l : List Bool) (hl : l.length = n) :
    List.ofFn (fun p : Fin n => l.getD p false) = l := by
  apply List.ext_getElem
  · simp [hl]
  · intro i h1 h2
    simp only [List.getElem_ofFn]
    rw [List.getD_eq_getElem _ _ h2]
section layout
variable {L m₁ : ℕ} {β : Type*} {I : Fin n → Elem w} {Q : List (Option (Word w))}
  {hv : Fin n → Option β} {ℓ : Fin L → Option (Fin n)} {s : Fin m₁ → Option (Fin n)}
theorem marks_iff (X : Fin n → Elem w) (t : Fin L) :
    marks ℓ X t = true ↔ ∃ i, ℓ t = some i ∧ i ∈ Uset X := by
  unfold marks
  cases hl : ℓ t with
  | none => simp
  | some i => simp [mem_Uset]
theorem U_lay (hL : LayOK hv ℓ s) (hreal : ∀ i, (hv i).isSome ↔ (I i).isSome) (i : Fin n)
    (hi : i ∈ Uset (tabX I Q s)) : ∃ t, ℓ t = some i := by
  obtain ⟨h1, h2, -⟩ := (uset_tab I Q s i).mp hi
  rcases (hL.2.2.2 i).mp ((hreal i).mpr h1) with h | h
  · exact h
  · exact absurd h h2
theorem cnt_eq (hL : LayOK hv ℓ s) (hreal : ∀ i, (hv i).isSome ↔ (I i).isSome) :
    cntM (marks ℓ (tabX I Q s)) = (Uset (tabX I Q s)).card := by
  classical
  unfold cntM
  have hsome : ∀ t ∈ Finset.univ.filter (fun t => marks ℓ (tabX I Q s) t = true), (ℓ t).isSome := by
    intro t ht
    obtain ⟨i, hi, -⟩ := (marks_iff _ t).mp (Finset.mem_filter.mp ht).2
    simp [hi]
  apply Finset.card_bij (fun t ht => (ℓ t).get (hsome t ht))
  · intro t ht
    obtain ⟨i, hi, hU⟩ := (marks_iff _ t).mp (Finset.mem_filter.mp ht).2
    simp only [hi, Option.get_some]; exact hU
  · intro a ha b hb e
    have ea := Option.some_get (hsome a ha)
    have eb := Option.some_get (hsome b hb)
    rw [e] at ea
    exact hL.1 a b _ ea.symm eb.symm
  · intro i hi
    obtain ⟨t, ht⟩ := U_lay hL hreal i hi
    refine ⟨t, ?_, by simp [ht]⟩
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    exact (marks_iff _ t).mpr ⟨i, ht, hi⟩
theorem iota_ok {θ : (Fin L → Bool) → List Bool → Fin n → Option (Fin L)} (hθ : ThetaOK θ)
    (hL : LayOK hv ℓ s) (hreal : ∀ i, (hv i).isSome ↔ (I i).isSome) (bits : List Bool)
    (hb : VL n (cntM (marks ℓ (tabX I Q s))) bits) :
    InjP (Uset (tabX I Q s)) (fun p => (θ (marks ℓ (tabX I Q s)) bits p).bind ℓ) ∧
      domL (fun p => (θ (marks ℓ (tabX I Q s)) bits p).bind ℓ) = bits := by
  obtain ⟨t1, t2, t3, t4⟩ := hθ _ bits hb
  set mk := marks ℓ (tabX I Q s)
  refine ⟨⟨fun p q i hp hq => ?_, fun p i hp => ?_, fun i hi => ?_⟩, ?_⟩
  · obtain ⟨t, ht, hti⟩ := Option.bind_eq_some_iff.mp hp
    obtain ⟨t', ht', hti'⟩ := Option.bind_eq_some_iff.mp hq
    have := hL.1 t t' i hti hti'
    subst this
    exact t1 p q t ht ht'
  · obtain ⟨t, ht, hti⟩ := Option.bind_eq_some_iff.mp hp
    obtain ⟨i', hi', hU⟩ := (marks_iff _ t).mp (t3 p t ht)
    rw [hti] at hi'; cases hi'; exact hU
  · obtain ⟨t, ht⟩ := U_lay hL hreal i hi
    obtain ⟨p, hp⟩ := t4 t ((marks_iff _ t).mpr ⟨i, ht, hi⟩)
    exact ⟨p, by simp [hp, ht]⟩
  · unfold domL
    have e : ∀ p : Fin n, ((θ mk bits p).bind ℓ).isSome = bits.getD p false := by
      intro p
      rw [← t2 p]
      cases hp : θ mk bits p with
      | none => rfl
      | some t =>
        obtain ⟨i, hi, -⟩ := (marks_iff _ t).mp (t3 p t hp)
        simp [hi]
    simp only [e]
    exact ofFn_getD bits hb.1
end layout
theorem gu_symm_iff {U : Finset (Fin n)} (γ : GU U) (x : Fin n) : γ.1.symm x ∈ U ↔ x ∈ U := by
  have := gu_iff γ (γ.1.symm x)
  rw [Equiv.apply_symm_apply] at this
  exact this.symm
theorem marks_relab {L : ℕ} (ℓ : Fin L → Option (Fin n)) (X : Fin n → Elem w)
    (γ : GU (Uset X)) : marks (relab γ.1 ℓ) X = marks ℓ X := by
  funext t
  unfold marks relab
  simp only [Function.comp]
  cases hl : ℓ t with
  | none => rfl
  | some i =>
    simp only [Option.map_some, Option.bind_some]
    have := gu_symm_iff γ i
    rw [mem_Uset, mem_Uset] at this
    rw [Bool.eq_iff_iff]; exact this
theorem outArr_relab {L : ℕ} (ℓ : Fin L → Option (Fin n)) (X : Fin n → Elem w)
    (θ' : Fin n → Option (Fin L)) (γ : Equiv.Perm (Fin n)) :
    outArr (relab γ ℓ) X θ' = placeArr X (relab γ (fun p => (θ' p).bind ℓ)) := by
  funext p
  unfold outArr placeArr relab
  simp only [Function.comp]
  cases h1 : θ' p with
  | none => rfl
  | some t =>
    simp only [Option.bind_some]
    cases h2 : ℓ t with
    | none => rfl
    | some i => rfl
theorem placeArr_canon (X : Fin n → Elem w) :
    ∃ ρ : Equiv.Perm (Fin n), placeArr X (canon n (Uset X)) = X ∘ ⇑ρ := by
  classical
  set U := Uset X
  have hU : U.card ≤ n := by simpa using Finset.card_le_univ U
  let A' : Fin n → Option (Fin n) := fun q => if q ∈ U then some q else none
  have hA' : InjP U A' := by
    refine ⟨fun p q i hp hq => ?_, fun p i hp => ?_, fun i hi => ⟨i, by simp [A', hi]⟩⟩
    · simp only [A'] at hp hq
      split_ifs at hp hq <;> simp_all
    · simp only [A'] at hp
      split_ifs at hp with h
      · cases hp; exact h
  obtain ⟨τ, hτ⟩ := trans_inj U (canon n U) A' (injP_canon U hU) hA'
  have e : placeArr X (canon n U) ∘ ⇑τ = X := by
    funext q
    simp only [Function.comp, placeArr, hτ q, A']
    by_cases hq : q ∈ U
    · simp [hq]
    · simp only [hq, if_false]
      exact (tabX_none_aux X q hq).symm
  refine ⟨τ.symm, funext fun q => ?_⟩
  have := congrFun e (τ.symm q)
  simp only [Function.comp, Equiv.apply_symm_apply] at this
  simpa using this
end SmallX
end
section
set_option autoImplicit false
namespace SmallX
open OblivRAM OblivHT OblivHT2 OblivRAMLib OblivRAMLib2.SecX OblivRAMLib2.SecXComb
variable {w n : ℕ}
theorem sum_inj_self {Ω M : Type*} [AddCommMonoid M] [DecidableEq Ω] (S : Finset Ω) (φ : Ω → Ω)
    (hφ : Function.Injective φ) (hS : ∀ x ∈ S, φ x ∈ S) (f : Ω → M) :
    ∑ x ∈ S, f (φ x) = ∑ x ∈ S, f x := by
  have himg : S.image φ = S := by
    apply Finset.eq_of_subset_of_card_le
    · intro y hy
      obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hy
      exact hS x hx
    · rw [Finset.card_image_of_injective S hφ]
  rw [← Finset.sum_image (fun x _ y _ h => hφ h), himg]
section core
variable {j L m₁ : ℕ} {Λ₁ : Type} [Fintype Λ₁] [Nonempty Λ₁]
  (act : Equiv.Perm (Fin n) → Equiv.Perm Λ₁)
  (lay : (Fin n → Option (Bins j)) → Λ₁ → Fin L → Option (Fin n))
  (stp : (Fin n → Option (Bins j)) → Λ₁ → Fin m₁ → Option (Fin n))
  (θ : (Fin L → Bool) → List Bool → Fin n → Option (Fin L))
  (I : Fin n → Elem w) (Q : List (Option (Word w)))
noncomputable def G1 {β : Type*} (Ψ : (Fin m₁ → Option (Fin n)) → (Fin n → Elem w) → PMF β)
    (ω : (Word w → Bins j) × Λ₁) : PMF β :=
  (seqSub n (cntM (marks (lay (hvec ω.1 I) ω.2) (tabX I Q (stp (hvec ω.1 I) ω.2))))).bind
    fun bits => Ψ (stp (hvec ω.1 I) ω.2) (outArr (lay (hvec ω.1 I) ω.2)
      (tabX I Q (stp (hvec ω.1 I) ω.2))
      (θ (marks (lay (hvec ω.1 I) ω.2) (tabX I Q (stp (hvec ω.1 I) ω.2))) bits))
noncomputable def G2 {β : Type*} (Ψ : (Fin m₁ → Option (Fin n)) → (Fin n → Elem w) → PMF β)
    (ω : (Word w → Bins j) × Λ₁) : PMF β :=
  (PMF.uniformOfFintype (Equiv.Perm (Fin n))).bind fun σ =>
    Ψ (stp (hvec ω.1 I) ω.2) (tabX I Q (stp (hvec ω.1 I) ω.2) ∘ ⇑σ)
variable {act lay stp θ I Q}
theorem G2_eq {β : Type*} (Ψ : (Fin m₁ → Option (Fin n)) → (Fin n → Elem w) → PMF β)
    (hval : ∀ hv l, LayOK hv (lay hv l) (stp hv l)) (hθ : ThetaOK θ)
    (F : Word w → Bins j) (l : Λ₁) (ℓ : Fin L → Option (Fin n)) (hℓ : ℓ = lay (hvec F I) l) :
    let s := stp (hvec F I) l
    let X := tabX I Q s
    (PMF.uniformOfFintype (GU (Uset X))).bind (fun γ =>
      (seqSub n (cntM (marks ℓ X))).bind fun bits =>
        Ψ s (outArr (relab γ.1 ℓ) X (θ (marks ℓ X) bits))) =
      G2 stp I Q Ψ (F, l) := by
  intro s X
  have hL := hval (hvec F I) l
  rw [← hℓ] at hL
  have hreal : ∀ i, (hvec F I i).isSome ↔ (I i).isSome := by
    intro i; simp [hvec]
  have hc := cnt_eq (Q := Q) hL hreal
  have hι := fun bits hb => iota_ok (Q := Q) hθ hL hreal bits hb
  simp only [outArr_relab]
  rw [PMF.bind_comm]
  have e1 : (seqSub n (cntM (marks ℓ X))).bind (fun bits =>
      (PMF.uniformOfFintype (GU (Uset X))).bind (fun γ =>
        Ψ s (placeArr X (relab γ.1 (fun p => (θ (marks ℓ X) bits p).bind ℓ))))) =
      ((seqSub n (Uset X).card).bind (fun bits =>
        (PMF.uniformOfFintype (GU (Uset X))).map (fun γ =>
          relab γ.1 (fun p => (θ (marks ℓ X) bits p).bind ℓ)))).bind
        (fun A => Ψ s (placeArr X A)) := by
    rw [hc, PMF.bind_bind]
    refine congrArg (PMF.bind _) (funext fun bits => ?_)
    rw [PMF.bind_map]; rfl
  rw [e1, relab_law (Uset X) _ (fun bits hb => hι bits (hc ▸ hb))]
  unfold idealL G2
  rw [PMF.bind_map]
  obtain ⟨ρ, hρ⟩ := placeArr_canon X
  have e2 : ((fun A => Ψ s (placeArr X A)) ∘ fun σ : Equiv.Perm (Fin n) => canon n (Uset X) ∘ ⇑σ) =
      (fun σ : Equiv.Perm (Fin n) => Ψ s (X ∘ ⇑σ)) ∘ (fun σ : Equiv.Perm (Fin n) => ρ * σ) := by
    funext σ
    simp only [Function.comp]
    congr 1
    have : placeArr X (canon n (Uset X) ∘ ⇑σ) = placeArr X (canon n (Uset X)) ∘ ⇑σ := rfl
    rw [this, hρ]; rfl
  rw [e2, ← PMF.bind_map]
  have := OblivRAMLib.uniform_map_equiv (Equiv.mulLeft ρ)
  rw [Equiv.coe_mulLeft] at this
  rw [this]
theorem G1_phi {β : Type*} (Ψ : (Fin m₁ → Option (Fin n)) → (Fin n → Elem w) → PMF β)
    (heq : ∀ (γ : Equiv.Perm (Fin n)) hv l, lay (hv ∘ γ) (act γ l) = relab γ (lay hv l) ∧
      stp (hv ∘ γ) (act γ l) = relab γ (stp hv l))
    (F : Word w → Bins j) (l : Λ₁) (hK : KeyOK I (Uset (tabX I Q (stp (hvec F I) l))))
    (γ : GU (Uset (tabX I Q (stp (hvec F I) l)))) :
    G1 lay stp θ I Q Ψ (F ∘ kperm hK γ, act γ.1 l) =
      (seqSub n (cntM (marks (lay (hvec F I) l) (tabX I Q (stp (hvec F I) l))))).bind fun bits =>
        Ψ (stp (hvec F I) l) (outArr (relab γ.1 (lay (hvec F I) l)) (tabX I Q (stp (hvec F I) l))
          (θ (marks (lay (hvec F I) l) (tabX I Q (stp (hvec F I) l))) bits)) := by
  unfold G1
  simp only
  rw [hvec_kperm hK γ F, (heq γ.1 _ l).1, (heq γ.1 _ l).2]
  have hfix : relab γ.1 (stp (hvec F I) l) = stp (hvec F I) l := by
    apply relab_fix
    intro p i hp hi
    exact ((uset_tab I Q _ i).mp hi).2.1 ⟨p, hp⟩
  rw [hfix, marks_relab]
theorem fiber_avg {β : Type*} (Ψ : (Fin m₁ → Option (Fin n)) → (Fin n → Elem w) → PMF β)
    (hval : ∀ hv l, LayOK hv (lay hv l) (stp hv l)) (hθ : ThetaOK θ)
    (heq : ∀ (γ : Equiv.Perm (Fin n)) hv l, lay (hv ∘ γ) (act γ l) = relab γ (lay hv l) ∧
      stp (hv ∘ γ) (act γ l) = relab γ (stp hv l))
    (ω : (Word w → Bins j) × Λ₁) (s0 : Fin m₁ → Option (Fin n))
    (hs : stp (hvec ω.1 I) ω.2 = s0) (hK : KeyOK I (Uset (tabX I Q s0))) :
    (PMF.uniformOfFintype (GU (Uset (tabX I Q s0)))).bind
      (fun γ => G1 lay stp θ I Q Ψ (ω.1 ∘ kperm hK γ, act γ.1 ω.2)) = G2 stp I Q Ψ ω := by
  subst hs
  simp only [G1_phi Ψ heq ω.1 ω.2 hK]
  exact G2_eq Ψ hval hθ ω.1 ω.2 _ rfl
theorem unif_bind_apply {T β : Type*} [Fintype T] [Nonempty T] (f : T → PMF β) (b : β) :
    ((PMF.uniformOfFintype T).bind f) b = ∑ γ, (Fintype.card T : ENNReal)⁻¹ * f γ b := by
  rw [PMF.bind_apply, tsum_fintype]
  simp only [PMF.uniformOfFintype_apply]
theorem exch_sum {β : Type*} (Ψ : (Fin m₁ → Option (Fin n)) → (Fin n → Elem w) → PMF β)
    (hval : ∀ hv l, LayOK hv (lay hv l) (stp hv l)) (hθ : ThetaOK θ)
    (heq : ∀ (γ : Equiv.Perm (Fin n)) hv l, lay (hv ∘ γ) (act γ l) = relab γ (lay hv l) ∧
      stp (hv ∘ γ) (act γ l) = relab γ (stp hv l))
    (hI : DistinctKeys I)
    (E : Finset ((Word w → Bins j) × Λ₁))
    (hE : ∀ ω ∈ E, ∀ κ : Equiv.Perm (Word w), (∀ d, some d ∈ Q → κ d = d) →
      ∀ π : Equiv.Perm (Fin n), (ω.1 ∘ κ, act π ω.2) ∈ E) (b : β) :
    ∑ ω ∈ E, G1 lay stp θ I Q Ψ ω b = ∑ ω ∈ E, G2 stp I Q Ψ ω b := by
  classical
  let g : (Word w → Bins j) × Λ₁ → (Fin m₁ → Option (Fin n)) := fun ω => stp (hvec ω.1 I) ω.2
  rw [← Finset.sum_fiberwise E g, ← Finset.sum_fiberwise E g]
  refine Finset.sum_congr rfl fun s0 _ => ?_
  set U := Uset (tabX I Q s0)
  have hK : KeyOK I U := keyOK_U I hI Q s0
  let Φ : GU U → (Word w → Bins j) × Λ₁ → (Word w → Bins j) × Λ₁ :=
    fun γ ω => (ω.1 ∘ kperm hK γ, act γ.1 ω.2)
  have hΦinj : ∀ γ, Function.Injective (Φ γ) := by
    intro γ a b h
    simp only [Φ, Prod.mk.injEq] at h
    obtain ⟨h1, h2⟩ := h
    apply Prod.ext
    · funext k
      have := congrFun h1 ((kperm hK γ).symm k)
      simpa using this
    · exact (act γ.1).injective h2
  have hΦmap : ∀ γ, ∀ ω ∈ E.filter (fun ω => g ω = s0), Φ γ ω ∈ E.filter (fun ω => g ω = s0) := by
    intro γ ω hω
    rw [Finset.mem_filter] at hω ⊢
    refine ⟨hE ω hω.1 _ (fun d hd => kperm_fix hK γ d (key_notQ I Q s0 d hd)) γ.1, ?_⟩
    simp only [g, Φ]
    rw [hvec_kperm hK γ, (heq γ.1 _ _).2]
    have hs : stp (hvec ω.1 I) ω.2 = s0 := hω.2
    rw [hs]
    apply relab_fix
    intro p i hp hi
    exact ((uset_tab I Q _ i).mp hi).2.1 ⟨p, hp⟩
  have key : ∀ γ : GU U, ∑ ω ∈ E.filter (fun ω => g ω = s0), G1 lay stp θ I Q Ψ (Φ γ ω) b =
      ∑ ω ∈ E.filter (fun ω => g ω = s0), G1 lay stp θ I Q Ψ ω b :=
    fun γ => sum_inj_self _ (Φ γ) (hΦinj γ) (hΦmap γ) (fun ω => G1 lay stp θ I Q Ψ ω b)
  have hcard : (Fintype.card (GU U) : ENNReal) ≠ 0 := by
    simp [Fintype.card_ne_zero]
  have hcard' : (Fintype.card (GU U) : ENNReal) ≠ ⊤ := ENNReal.natCast_ne_top _
  calc ∑ ω ∈ E.filter (fun ω => g ω = s0), G1 lay stp θ I Q Ψ ω b
      = ∑ γ : GU U, (Fintype.card (GU U) : ENNReal)⁻¹ *
          ∑ ω ∈ E.filter (fun ω => g ω = s0), G1 lay stp θ I Q Ψ ω b := by
        rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, ← mul_assoc,
          ENNReal.mul_inv_cancel hcard hcard', one_mul]
    _ = ∑ γ : GU U, (Fintype.card (GU U) : ENNReal)⁻¹ *
          ∑ ω ∈ E.filter (fun ω => g ω = s0), G1 lay stp θ I Q Ψ (Φ γ ω) b := by
        simp only [key]
    _ = ∑ ω ∈ E.filter (fun ω => g ω = s0),
          ((PMF.uniformOfFintype (GU U)).bind fun γ => G1 lay stp θ I Q Ψ (Φ γ ω)) b := by
        simp only [unif_bind_apply, Finset.mul_sum]
        exact Finset.sum_comm
    _ = ∑ ω ∈ E.filter (fun ω => g ω = s0), G2 stp I Q Ψ ω b := by
        refine Finset.sum_congr rfl fun ω hω => ?_
        rw [fiber_avg Ψ hval hθ heq ω s0 (Finset.mem_filter.mp hω).2 hK]
theorem exch_core {β : Type*} (Ψ : (Fin m₁ → Option (Fin n)) → (Fin n → Elem w) → PMF β)
    (hval : ∀ hv l, LayOK hv (lay hv l) (stp hv l)) (hθ : ThetaOK θ)
    (heq : ∀ (γ : Equiv.Perm (Fin n)) hv l, lay (hv ∘ γ) (act γ l) = relab γ (lay hv l) ∧
      stp (hv ∘ γ) (act γ l) = relab γ (stp hv l))
    (hI : DistinctKeys I)
    (E : Finset ((Word w → Bins j) × Λ₁)) (hEn : E.Nonempty)
    (hE : ∀ ω ∈ E, ∀ κ : Equiv.Perm (Word w), (∀ d, some d ∈ Q → κ d = d) →
      ∀ π : Equiv.Perm (Fin n), (ω.1 ∘ κ, act π ω.2) ∈ E) :
    (PMF.uniformOfFinset E hEn).bind (G1 lay stp θ I Q Ψ) =
      (PMF.uniformOfFinset E hEn).bind (G2 stp I Q Ψ) := by
  classical
  ext b
  rw [PMF.bind_apply, PMF.bind_apply, tsum_eq_sum (s := E), tsum_eq_sum (s := E)]
  · have h1 : ∀ G : (Word w → Bins j) × Λ₁ → PMF β,
        ∑ ω ∈ E, (PMF.uniformOfFinset E hEn ω) * G ω b = (E.card : ENNReal)⁻¹ * ∑ ω ∈ E, G ω b := by
      intro G
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun ω hω => by rw [PMF.uniformOfFinset_apply_of_mem (hs := hEn) hω]
    rw [h1, h1, exch_sum Ψ hval hθ heq hI E hE b]
  all_goals
    intro ω hω
    simp [PMF.uniformOfFinset_apply, hω]
end core
end SmallX
end
section
set_option autoImplicit false
namespace SmallX
open OblivRAM OblivHT OblivHT2 OblivRAMLib OblivRAMLib.TwoChoice OblivRAMLib2.SecX
  OblivRAMLib2.SecXComb
open OblivRAMLib.ScanHT (unvisited_some queried_snoc unvisited_nil idealLookups_congr)
variable {w n : ℕ}
theorem placedSet_card {m₁ : ℕ} (s : Fin m₁ → Option (Fin n)) : (placedSet s).card ≤ m₁ := by
  classical
  have : (placedSet s).card ≤ (Finset.univ.image s).card := by
    apply Finset.card_le_card_of_injOn (fun i => some i)
    · intro i hi
      obtain ⟨p, hp⟩ := (mem_placedSet s i).mp hi
      simp only [Finset.coe_image, Finset.coe_univ, Set.image_univ, Set.mem_range]
      exact ⟨p, hp⟩
    · intro a _ b _ h; exact Option.some.inj h
  exact this.trans (Finset.card_image_le.trans (by simp))
theorem injP_placed {m₁ : ℕ} (s : Fin m₁ → Option (Fin n))
    (hs : ∀ p q i, s p = some i → s q = some i → p = q) : InjP (placedSet s) s :=
  ⟨hs, fun p i hp => (mem_placedSet s i).mpr ⟨p, hp⟩, fun i hi => (mem_placedSet s i).mp hi⟩
theorem stash_unif {m₁ : ℕ} (s : Fin m₁ → Option (Fin n))
    (hs : ∀ p q i, s p = some i → s q = some i → p = q) :
    (PMF.uniformOfFintype (Equiv.Perm (Fin m₁))).map (fun τ : Equiv.Perm (Fin m₁) => s ∘ ⇑τ) =
      (PMF.uniformOfFintype (Equiv.Perm (Fin m₁))).map
        (fun σ : Equiv.Perm (Fin m₁) => canon m₁ (placedSet s) ∘ ⇑σ) := by
  obtain ⟨ρ, hρ⟩ := trans_inj (placedSet s) (canon m₁ (placedSet s)) s
    (injP_canon _ (placedSet_card s)) (injP_placed s hs)
  have e : (fun τ : Equiv.Perm (Fin m₁) => s ∘ ⇑τ) =
      (fun σ : Equiv.Perm (Fin m₁) => canon m₁ (placedSet s) ∘ ⇑σ) ∘ (fun τ => ρ * τ) := by
    funext τ q
    simp [hρ]
  rw [e, ← PMF.map_comp]
  have := OblivRAMLib.uniform_map_equiv (Equiv.mulLeft ρ)
  rw [Equiv.coe_mulLeft] at this
  rw [this]
section kernel
variable {j L m₁ : ℕ} {Λ₁ : Type} [Fintype Λ₁] [Nonempty Λ₁]
open Classical in
noncomputable def kapB (stp : (Fin n → Option (Bins j)) → Λ₁ → Fin m₁ → Option (Fin n))
    (LT : Bins j → Trace) : StashKernel w n m₁ 0 := fun I Q _ h =>
  if hE : (Finset.univ.filter fun ω : (Word w → Bins j) × Λ₁ => condQ LT Q ω.1 h).Nonempty then
    (PMF.uniformOfFinset _ hE).map fun ω =>
      (canon m₁ (placedSet (stp (hvec ω.1 I) ω.2)), fun _ => none)
  else PMF.pure (fun _ => none, fun _ => none)
theorem kapB_ok (lay : (Fin n → Option (Bins j)) → Λ₁ → Fin L → Option (Fin n))
    (stp : (Fin n → Option (Bins j)) → Λ₁ → Fin m₁ → Option (Fin n))
    (hval : ∀ hv l, LayOK hv (lay hv l) (stp hv l)) (LT : Bins j → Trace) :
    KernelOK (kapB (w := w) stp LT) := by
  classical
  intro I Q tb h f hf
  unfold kapB at hf
  split_ifs at hf with hE
  · rw [PMF.support_map] at hf
    obtain ⟨ω, -, rfl⟩ := hf
    set s := stp (hvec ω.1 I) ω.2
    have hinj := injP_canon (m := m₁) (placedSet s) (placedSet_card s)
    refine ⟨fun p q i hp hq => hinj.1 p q i hp hq, fun p _ i hp => p.elim0,
      fun _ q _ _ _ => q.elim0, fun p i hp => ?_, fun p => p.elim0⟩
    have hpl := (mem_placedSet s i).mp (hinj.2.1 p i hp)
    have h1 := ((hval (hvec ω.1 I) ω.2).2.2.2 i).mpr (Or.inr hpl)
    simpa [hvec] using h1
  · simp only [PMF.support_pure, Set.mem_singleton_iff] at hf
    subst hf
    refine ⟨fun p => by simp, fun p => p.elim0, fun _ q => q.elim0, fun p => by simp,
      fun p => p.elim0⟩
end kernel
section fiber
variable {j L m₁ : ℕ} {Λ₁ : Type} [Fintype Λ₁] [Nonempty Λ₁]
  {act : Equiv.Perm (Fin n) → Equiv.Perm Λ₁}
  {lay : (Fin n → Option (Bins j)) → Λ₁ → Fin L → Option (Fin n)}
  {stp : (Fin n → Option (Bins j)) → Λ₁ → Fin m₁ → Option (Fin n)}
  {θ : (Fin L → Bool) → List Bool → Fin n → Option (Fin L)}
noncomputable def Rr (lay : (Fin n → Option (Bins j)) → Λ₁ → Fin L → Option (Fin n))
    (stp : (Fin n → Option (Bins j)) → Λ₁ → Fin m₁ → Option (Fin n))
    (θ : (Fin L → Bool) → List Bool → Fin n → Option (Fin L)) (I : Fin n → Elem w)
    (Q : List (Option (Word w))) (tb te : Trace) (h : LHist w) (ω : (Word w → Bins j) × Λ₁) :
    PMF (Option (OutcomeX w n m₁ 0)) :=
  (PMF.uniformOfFintype (Equiv.Perm (Fin m₁))).bind fun τ =>
    extB θ te tb (placeArr I (stp (hvec ω.1 I) ω.2 ∘ ⇑τ)) (fun i => i.elim0) (lay (hvec ω.1 I) ω.2)
      (tabX I Q (stp (hvec ω.1 I) ω.2)) h
noncomputable def Idl (stp : (Fin n → Option (Bins j)) → Λ₁ → Fin m₁ → Option (Fin n))
    (I : Fin n → Elem w) (Q : List (Option (Word w))) (tb te : Trace) (h : LHist w)
    (ω : (Word w → Bins j) × Λ₁) : PMF (Option (OutcomeX w n m₁ 0)) :=
  (PMF.uniformOfFintype (Equiv.Perm (Fin m₁))).bind fun σ₁ : Equiv.Perm (Fin m₁) =>
    (PMF.uniformOfFintype (Equiv.Perm (Fin n))).map fun σ : Equiv.Perm (Fin n) =>
      some (tb, placeArr I (canon m₁ (placedSet (stp (hvec ω.1 I) ω.2)) ∘ ⇑σ₁), fun i => i.elim0, h,
        tabX I Q (stp (hvec ω.1 I) ω.2) ∘ ⇑σ, te)
noncomputable def PsiB (I : Fin n → Elem w) (tb te : Trace) (h : LHist w)
    (s : Fin m₁ → Option (Fin n)) (X : Fin n → Elem w) : PMF (Option (OutcomeX w n m₁ 0)) :=
  (PMF.uniformOfFintype (Equiv.Perm (Fin m₁))).bind fun τ =>
    PMF.pure (some (tb, placeArr I (s ∘ ⇑τ), fun i => i.elim0, h, X, te))
theorem Rr_eq (I : Fin n → Elem w) (Q : List (Option (Word w))) (tb te : Trace) (h : LHist w)
    (ω : (Word w → Bins j) × Λ₁) :
    Rr lay stp θ I Q tb te h ω = G1 lay stp θ I Q (PsiB I tb te h) ω := by
  unfold Rr G1 PsiB extB
  rw [PMF.bind_comm]
  refine congrArg (PMF.bind _) (funext fun τ => ?_)
  rw [← PMF.bind_pure_comp]
  rfl
theorem Idl_eq (hval : ∀ hv l, LayOK hv (lay hv l) (stp hv l))
    (I : Fin n → Elem w) (Q : List (Option (Word w))) (tb te : Trace) (h : LHist w)
    (ω : (Word w → Bins j) × Λ₁) :
    Idl stp I Q tb te h ω = G2 stp I Q (PsiB I tb te h) ω := by
  unfold Idl G2 PsiB
  rw [PMF.bind_comm]
  set s := stp (hvec ω.1 I) ω.2
  have e1 : ∀ σ₁ : Equiv.Perm (Fin m₁),
      (PMF.uniformOfFintype (Equiv.Perm (Fin n))).map (fun σ : Equiv.Perm (Fin n) =>
        (some (tb, placeArr I (canon m₁ (placedSet s) ∘ ⇑σ₁), fun i => i.elim0, h,
          tabX I Q s ∘ ⇑σ, te) : Option (OutcomeX w n m₁ 0))) =
      (PMF.uniformOfFintype (Equiv.Perm (Fin n))).bind (fun σ : Equiv.Perm (Fin n) =>
        PMF.pure (some (tb, placeArr I (canon m₁ (placedSet s) ∘ ⇑σ₁), fun i => i.elim0, h,
          tabX I Q s ∘ ⇑σ, te))) := fun σ₁ => (PMF.bind_pure_comp _ _).symm
  simp only [e1]
  have hst := stash_unif s (hval (hvec ω.1 I) ω.2).2.1
  have k1 := congrArg (fun μ => μ.bind (fun A : Fin m₁ → Option (Fin n) =>
    (PMF.uniformOfFintype (Equiv.Perm (Fin n))).bind (fun σ : Equiv.Perm (Fin n) =>
      (PMF.pure (some (tb, placeArr I A, fun i => i.elim0, h, tabX I Q s ∘ ⇑σ, te)) :
        PMF (Option (OutcomeX w n m₁ 0)))))) hst
  simp only [PMF.bind_map] at k1
  exact k1.symm
theorem fiber_h (S_val : ∀ hv l, LayOK hv (lay hv l) (stp hv l)) (hθ : ThetaOK θ)
    (heq : ∀ (γ : Equiv.Perm (Fin n)) hv l, lay (hv ∘ γ) (act γ l) = relab γ (lay hv l) ∧
      stp (hv ∘ γ) (act γ l) = relab γ (stp hv l))
    (I : Fin n → Elem w) (hI : DistinctKeys I) (Q : List (Option (Word w))) (tb te : Trace)
    (h : LHist w) (E : Finset ((Word w → Bins j) × Λ₁)) (hEn : E.Nonempty)
    (hE : ∀ ω ∈ E, ∀ κ : Equiv.Perm (Word w), (∀ d, some d ∈ Q → κ d = d) →
      ∀ π : Equiv.Perm (Fin n), (ω.1 ∘ κ, act π ω.2) ∈ E) :
    (PMF.uniformOfFinset E hEn).bind (Rr lay stp θ I Q tb te h) =
      (PMF.uniformOfFinset E hEn).bind (Idl stp I Q tb te h) := by
  have e1 : Rr lay stp θ I Q tb te h = G1 lay stp θ I Q (PsiB I tb te h) :=
    funext (Rr_eq I Q tb te h)
  have e2 : Idl stp I Q tb te h = G2 stp I Q (PsiB I tb te h) :=
    funext (Idl_eq S_val I Q tb te h)
  rw [e1, e2]
  exact exch_core (act := act) _ S_val hθ heq hI E hEn hE
end fiber
section main
variable {K : ℕ} {M : Machine w K} {fuel j m₁ L : ℕ} {H : Oracle w → Word w → Bins j}
  {Λ₁ : Type} [Fintype Λ₁] [Nonempty Λ₁] {act : Equiv.Perm (Fin n) → Equiv.Perm Λ₁}
  {lay : (Fin n → Option (Bins j)) → Λ₁ → Fin L → Option (Fin n)}
  {stp : (Fin n → Option (Bins j)) → Λ₁ → Fin m₁ → Option (Fin n)}
  {ν : PMF Trace} {θ : (Fin L → Bool) → List Bool → Fin n → Option (Fin L)}
  {Rep : Oracle w → (Fin L → Option (Fin n)) → (Fin n → Elem w) → Regs w K → Mem w → Prop}
  {Good : Oracle w → (Fin n → Elem w) → Prop} {te : Trace} {LT : Bins j → Trace}
noncomputable def SimB (ν : PMF Trace) (te : Trace) (LT : Bins j → Trace) (T : ℕ) :
    PMF (List Trace) :=
  ν.bind fun tb => (seqS _ T).map fun l => tb :: (l.map LT ++ [te])
theorem hyb_rearr (a : OblivHT.Adversary w n) (T : ℕ) :
    (PMF.uniformOfFintype (Word w → Bins j)).bind (fun F =>
      ((PMF.uniformOfFintype (Λ₁ × Equiv.Perm (Fin m₁))).bind (fun l => ν.map fun t => (l, t))).bind
        fun lt => (OblivRAMLib.realP a.next (nx j LT a) F T []).bind fun h =>
          extB θ te lt.2 (placeArr a.input (stp (hvec F a.input) lt.1.1 ∘ ⇑lt.1.2))
            (fun i => i.elim0) (lay (hvec F a.input) lt.1.1)
            (unvisited (dropS (placedSet (stp (hvec F a.input) lt.1.1)) a.input) (queried a h)) h) =
    ν.bind fun tb => (PMF.uniformOfFintype ((Word w → Bins j) × Λ₁)).bind fun ω =>
      (OblivRAMLib.realP a.next (nx j LT a) ω.1 T []).bind fun h =>
        Rr lay stp θ a.input (queried a h) tb te h ω := by
  set X : (Word w → Bins j) → Λ₁ → Equiv.Perm (Fin m₁) → Trace → LHist w →
      PMF (Option (OutcomeX w n m₁ 0)) := fun F l τ t h =>
    extB θ te t (placeArr a.input (stp (hvec F a.input) l ∘ ⇑τ))
      (fun i => i.elim0) (lay (hvec F a.input) l)
      (unvisited (dropS (placedSet (stp (hvec F a.input) l)) a.input) (queried a h)) h with hX
  set RP := fun F : Word w → Bins j => OblivRAMLib.realP a.next (nx j LT a) F T [] with hRP
  calc _ = (PMF.uniformOfFintype (Word w → Bins j)).bind (fun F =>
        (PMF.uniformOfFintype Λ₁).bind fun l => (PMF.uniformOfFintype (Equiv.Perm (Fin m₁))).bind
          fun τ => ν.bind fun t => (RP F).bind fun h => X F l τ t h) := by
        refine congrArg (PMF.bind _) (funext fun F => ?_)
        rw [OblivRAMLib.uniform_prod, PMF.bind_bind, PMF.bind_bind]
        refine congrArg (PMF.bind _) (funext fun l => ?_)
        rw [PMF.bind_map]
        refine congrArg (PMF.bind _) (funext fun τ => ?_)
        simp only [Function.comp, PMF.bind_map]
        rfl
    _ = (PMF.uniformOfFintype (Word w → Bins j)).bind (fun F =>
        (PMF.uniformOfFintype Λ₁).bind fun l => ν.bind fun t => (RP F).bind fun h =>
          (PMF.uniformOfFintype (Equiv.Perm (Fin m₁))).bind fun τ => X F l τ t h) := by
        refine congrArg (PMF.bind _) (funext fun F => ?_)
        refine congrArg (PMF.bind _) (funext fun l => ?_)
        rw [PMF.bind_comm]
        refine congrArg (PMF.bind _) (funext fun t => ?_)
        rw [PMF.bind_comm]
    _ = ν.bind (fun t => (PMF.uniformOfFintype (Word w → Bins j)).bind fun F =>
        (PMF.uniformOfFintype Λ₁).bind fun l => (RP F).bind fun h =>
          (PMF.uniformOfFintype (Equiv.Perm (Fin m₁))).bind fun τ => X F l τ t h) := by
        have e : ∀ F : Word w → Bins j, ((PMF.uniformOfFintype Λ₁).bind fun l => ν.bind fun t =>
            (RP F).bind fun h => (PMF.uniformOfFintype (Equiv.Perm (Fin m₁))).bind fun τ =>
              X F l τ t h) = ν.bind fun t => (PMF.uniformOfFintype Λ₁).bind fun l =>
            (RP F).bind fun h => (PMF.uniformOfFintype (Equiv.Perm (Fin m₁))).bind fun τ =>
              X F l τ t h := fun F => PMF.bind_comm _ _ _
        simp only [e]
        exact PMF.bind_comm _ _ _
    _ = _ := by
        refine congrArg (PMF.bind _) (funext fun t => ?_)
        rw [OblivRAMLib.uniform_prod, PMF.bind_bind]
        refine congrArg (PMF.bind _) (funext fun F => ?_)
        rw [PMF.bind_map]
        rfl
theorem cond_split (a : OblivHT.Adversary w n) (T : ℕ) (tb : Trace) :
    (PMF.uniformOfFintype ((Word w → Bins j) × Λ₁)).bind (fun ω =>
      (OblivRAMLib.realP a.next (nx j LT a) ω.1 T []).bind fun h =>
        Rr lay stp θ a.input (queried a h) tb te h ω) =
    ((PMF.uniformOfFintype ((Word w → Bins j) × Λ₁)).bind fun ω =>
      OblivRAMLib.realP a.next (nx j LT a) ω.1 T []).bind fun h =>
        (OblivRAMLib2.SecXCond.kappa a.next LT (fun ω : (Word w → Bins j) × Λ₁ => ω.1) id
          (Classical.arbitrary _) h).bind (Rr lay stp θ a.input (queried a h) tb te h) := by
  have hd := OblivRAMLib2.SecXCond.disint a.next (fun h => idealAnswer a.input (a.next h)) LT
    (fun ω : (Word w → Bins j) × Λ₁ => ω.1) id (Classical.arbitrary _) T
  have e3 : nx j LT a = OblivRAMLib2.SecXCond.nxA (fun h => idealAnswer a.input (a.next h)) LT :=
    rfl
  have k := congrArg (fun μ => μ.bind (fun p : LHist w × ((Word w → Bins j) × Λ₁) =>
    Rr lay stp θ a.input (queried a p.1) tb te p.1 p.2)) hd
  simp only [PMF.bind_bind, PMF.bind_map] at k
  rw [e3, PMF.bind_bind]
  exact k
theorem marg_eq (a : OblivHT.Adversary w n) (ha : Valid a) (T : ℕ) :
    ((PMF.uniformOfFintype ((Word w → Bins j) × Λ₁)).bind fun ω =>
      OblivRAMLib.realP a.next (nx j LT a) ω.1 T []) =
    (seqS _ T).map (fun l =>
      idealLookups a (fun i => (l.map LT ++ [te]).getD (i - ([] : LHist w).length - 1) []) T []) := by
  rw [OblivRAMLib.uniform_prod, PMF.bind_bind]
  have e : ∀ F : Word w → Bins j, ((PMF.uniformOfFintype Λ₁).map (Prod.mk F)).bind
      (fun ω : (Word w → Bins j) × Λ₁ => OblivRAMLib.realP a.next (nx j LT a) ω.1 T []) =
      OblivRAMLib.realP a.next (nx j LT a) F T [] := by
    intro F; rw [PMF.bind_map]
    show (PMF.uniformOfFintype Λ₁).bind (fun _ => OblivRAMLib.realP a.next (nx j LT a) F T []) = _
    exact PMF.bind_const _ _
  simp only [e]
  have := adaptive_lazy (D := Word w) (X := Bins j) a.next (nx j LT a)
    (fun h => {k | some k ∈ queried a h})
    (fun h k hk => ha.2 h k hk)
    (fun h x k hk => by
      simp only [Set.mem_ofPred_eq, nx, queried_snoc, List.mem_append] at hk ⊢; exact Or.inl hk)
    (fun h k hk x => by simp [nx, queried_snoc, hk]) T []
  rw [this, idealP_eq te LT a T []]
theorem secureB_of_spec (hw : 2 ≤ w)
    (S : SpecB M fuel j m₁ L H Λ₁ act lay stp ν θ Rep Good te LT)
    (hH : (PMF.uniformOfFintype (Oracle w)).map H = PMF.uniformOfFintype (Word w → Bins j))
    (ε : ℝ) (hε : ∀ I : Fin n → Elem w, DistinctKeys I →
      ((PMF.uniformOfFintype (Oracle w)).toOuterMeasure {O | ¬ Good O I}).toReal ≤ ε) :
    HTSecureX n m₁ 0 M fuel ε := by
  classical
  refine ⟨SimB ν te LT, kapB stp LT, kapB_ok lay stp S.valid LT, fun a T ha => ?_⟩
  set I := a.input with hI
  have hclose : Close (realExpX m₁ 0 M fuel a T)
      ((PMF.uniformOfFintype (Oracle w)).bind (hyb j m₁ L H Λ₁ lay stp ν θ te LT a T)) ε := by
    refine close_mono (close_bind_of_eq_off _ _ _ {O | ¬ Good O I} ?_) (hε _ ha.1)
    intro O hO
    simp only [Set.mem_ofPred_eq, not_not] at hO
    exact realB_eq hw S a ha O hO T
  have hideal : (PMF.uniformOfFintype (Oracle w)).bind (hyb j m₁ L H Λ₁ lay stp ν θ te LT a T) =
      idealExpX m₁ 0 (SimB ν te LT) (kapB stp LT) a T := by
    have h1 := hyb_rearr (ν := ν) (θ := θ) (te := te) (LT := LT) (lay := lay) (stp := stp) a T
    rw [← hH, PMF.bind_map] at h1
    have h2 : (PMF.uniformOfFintype (Oracle w)).bind (hyb j m₁ L H Λ₁ lay stp ν θ te LT a T) =
        _ := h1
    rw [h2]
    simp only [cond_split a T, marg_eq (te := te) a ha T, PMF.bind_map]
    simp only [OblivHT2.idealExpX, SimB, PMF.bind_bind, PMF.bind_map]
    refine congrArg (PMF.bind _) (funext fun tb => ?_)
    apply bind_congr_support
    intro l hl
    have hlen := seqS_length T l hl
    simp only [Function.comp_apply]
    have hS : idealLookups a (fun i => (tb :: (l.map LT ++ [te])).getD i []) T [] =
        idealLookups a (fun i => (l.map LT ++ [te]).getD (i - 0 - 1) []) T [] := by
      apply idealLookups_congr
      intro i hi _
      simp only [List.length_nil] at hi
      obtain ⟨i', rfl⟩ : ∃ i', i = i' + 1 := ⟨i - 1, by omega⟩
      simp
    have hte : (tb :: (l.map LT ++ [te])).getD (T + 1) [] = te := by
      rw [List.getD_cons_succ, List.getD_append_right _ _ _ _ (by simp [hlen])]
      simp [hlen]
    simp only [List.length_nil, hS, hte, List.getD_cons_zero]
    set h := idealLookups a (fun i => (l.map LT ++ [te]).getD (i - 0 - 1) []) T []
    have hsupp : h ∈ ((PMF.uniformOfFintype ((Word w → Bins j) × Λ₁)).bind fun ω =>
        OblivRAMLib.realP a.next (nx j LT a) ω.1 T []).support := by
      rw [marg_eq (te := te) a ha T, PMF.support_map]
      exact ⟨l, hl, rfl⟩
    rw [PMF.mem_support_bind_iff] at hsupp
    obtain ⟨ω0, -, hω0⟩ := hsupp
    obtain ⟨c, hc⟩ := OblivRAMLib2.SecXCond.realP_factor a.next
      (fun h => idealAnswer a.input (a.next h)) LT T [] h
    have hω0' : OblivRAMLib2.SecXCond.cond a.next LT ω0.1 [] h := by
      rw [PMF.mem_support_iff] at hω0
      have := hc ω0.1
      by_contra hn
      rw [if_neg hn] at this
      exact hω0 this
    set E' := Finset.univ.filter fun ω : (Word w → Bins j) × Λ₁ => condQ LT (queried a h) ω.1 h
      with hE'def
    have hEE : (Finset.univ.filter fun ω : (Word w → Bins j) × Λ₁ =>
        OblivRAMLib2.SecXCond.cond a.next LT ω.1 [] h) = E' :=
      Finset.filter_congr fun ω _ => cond_iff LT a ω.1 h
    have hE'n : E'.Nonempty := ⟨ω0, by
      rw [← hEE]; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hω0'⟩⟩
    have hEn : (Finset.univ.filter fun ω : (Word w → Bins j) × Λ₁ =>
        OblivRAMLib2.SecXCond.cond a.next LT ω.1 [] h).Nonempty := hEE ▸ hE'n
    have unif_congr : ∀ (s t : Finset ((Word w → Bins j) × Λ₁)) (hst : s = t) (hs : s.Nonempty)
        (ht : t.Nonempty), PMF.uniformOfFinset s hs = PMF.uniformOfFinset t ht := by
      intro s t hst hs ht; subst hst; rfl
    have hkap : OblivRAMLib2.SecXCond.kappa a.next LT (fun ω : (Word w → Bins j) × Λ₁ => ω.1) id
        (Classical.arbitrary _) h = PMF.uniformOfFinset E' hE'n := by
      unfold OblivRAMLib2.SecXCond.kappa
      rw [dif_pos hEn, PMF.map_id]
      exact unif_congr _ _ hEE _ _
    have hkapB : kapB stp LT a.input (queried a h) tb h = (PMF.uniformOfFinset E' hE'n).map
        (fun ω => (canon m₁ (placedSet (stp (hvec ω.1 a.input) ω.2)), fun _ => none)) := by
      unfold kapB
      rw [dif_pos hE'n]
    have hclos : ∀ ω ∈ E', ∀ κ : Equiv.Perm (Word w), (∀ d, some d ∈ queried a h → κ d = d) →
        ∀ π : Equiv.Perm (Fin n), (ω.1 ∘ κ, act π ω.2) ∈ E' := by
      intro ω hω κ hκ π
      rw [hE'def, Finset.mem_filter] at hω ⊢
      refine ⟨Finset.mem_univ _, ?_⟩
      intro i d hq e he
      have hd : some d ∈ queried a h := List.mem_of_getElem? hq
      simp only [Function.comp_apply, hκ d hd]
      exact hω.2 i d hq e he
    rw [hkap, hkapB, PMF.bind_map,
      fiber_h S.valid S.theta S.equiv a.input ha.1 (queried a h) tb te h E' hE'n hclos]
    apply bind_congr_support
    intro ω _
    set sω := stp (hvec ω.1 a.input) ω.2
    have hc := placedSet_card sω
    simp only [Function.comp_apply, Idl]
    refine congrArg (PMF.bind _) (funext fun σ₁ => ?_)
    have htab : (fun i => if Placed (canon m₁ (placedSet sω)) i ∨
        Placed (fun _ : Fin 0 => (none : Option (Fin n))) i
        then none else unvisited a.input (queried a h) i) = tabX a.input (queried a h) sω := by
      funext i
      unfold tabX
      rw [unv_dropS]
      have hp0 : ¬ Placed (fun _ : Fin 0 => (none : Option (Fin n))) i := fun ⟨p, _⟩ => p.elim0
      by_cases hi : i ∈ placedSet sω
      · rw [if_pos (Or.inl ((placed_canon _ hc i).mpr hi)), if_pos hi]
      · rw [if_neg (by rintro (h1 | h1); exacts [hi ((placed_canon _ hc i).mp h1), hp0 h1]),
          if_neg hi]
    symm
    apply OblivRAMLib.bind_const_eq
    intro σ₂
    congr 1; funext σ
    rw [htab, fin0_eq ((placeArr a.input fun _ : Fin 0 => (none : Option (Fin n))) ∘ ⇑σ₂)
      (fun i => i.elim0)]
    rfl
  rw [← hideal]; exact hclose
end main
end SmallX
end
section
set_option autoImplicit false
namespace OblivRAMLib2.CkxM
open OblivRAM OblivHT OblivRAMLib OblivRAMLib2.ScanHT2 OblivRAMLib2.Embed3 OblivRAMLib2.CkxMach
variable {w : ℕ}
theorem LT_lengthX (L : CLook4.Lay) (b : Fin (2 ^ L.j) × Fin (2 ^ L.j)) :
    (CLook4.LT L b).length = CLook4.nS L * 4 := by
  simp [CLook4.LT, CLook4.slotTrace, List.length_flatMap]
theorem LT_addrX (j T0 P : ℕ) (hPj : 2 * P = 2 ^ j)
    (b : Fin (2 ^ j) × Fin (2 ^ j)) :
    ∀ e ∈ CLook4.LT (CkxLook.lay j T0 P 0) b, e.2 < T0 + 4 * (6 * P + 3) := by
  intro e he
  simp only [CLook4.LT, List.mem_flatMap, List.mem_range] at he
  obtain ⟨i, hi, he⟩ := he
  obtain ⟨z, hz, hq⟩ := CkxLook.slot_z j T0 P 0 b.1.val b.2.val i (by rw [hPj]; exact b.1.isLt)
    (by rw [hPj]; exact b.2.isLt) hi
  simp only [CLook4.slotTrace, hq, List.mem_cons, List.not_mem_nil, or_false] at he
  rcases he with rfl | rfl | rfl | rfl <;> simp <;> omega
theorem regOK_finX (L : CLook4.Lay) (r : Rg w) (m : Mem w) (B0 B1 : Fin (2 ^ L.j)) (J : ℕ)
    (h1 : r iGh = Word.zero w) (h2 : r iJ = Word.zero w) (h3 : r iG = Word.zero w) :
    RegOK (CLook4.finL (CLook4.stC L (CLook4.r0Of L r B0 B1, m) J).1) := by
  refine ⟨by simp [CLook4.finL, iP, iI, iF], by simp [CLook4.finL, iP, iI, iF],
    by simp [CLook4.finL, iP, iI, iF], ?_, ?_, ?_⟩
  · rw [CkxLook.regs_keep L r m B0 B1 _ _ (Or.inl rfl)]; exact h1
  · rw [CkxLook.regs_keep L r m B0 B1 _ _ (Or.inr (Or.inl rfl))]; exact h2
  · rw [CkxLook.regs_keep L r m B0 B1 _ _ (Or.inr (Or.inr rfl))]; exact h3
theorem lookup_costX0 (j T0 P : ℕ) (hw : 2 ≤ w) (h4 : 4 < 2 ^ w) (h6 : 6 < 2 ^ w) (hjw : j ≤ w)
    (hPj : 2 * P = 2 ^ j) (M : Machine w 960)
    (hM : ∀ r : Rg w, r 0 = one w → r 2 ≠ CLook4.four w → r 2 ≠ two w →
      M.step r = CLook4.lstep (CkxLook.lay j T0 P 0) r)
    (hH : ∀ r : Rg w, r 2 = CLook4.four w → M.step r = .halt) (f : ℕ) (hf : 27 < f)
    (O : Oracle w) (r : Rg w) (m : Mem w) (kq : Option (Word w)) (hR : RegOK r) :
    ∀ y ∈ (M.run O f (setIn r (lookupCmd kq)) m).support,
      ∃ r' m' t, y = some (r', m', t) ∧ RegOK r' ∧ t.length = 24 ∧
        ∀ e ∈ t, e.2 < T0 + 4 * (6 * P + 3) := by
  obtain ⟨oP, oI, oF, oGh, oJ, oG⟩ := hR
  set L := CkxLook.lay j T0 P 0 with hLdef
  have hL1 : L.T0 + 12 * 2 ^ L.j ≤ L.SCR := by simp only [L, CkxLook.lay]; rw [← hPj]; omega
  have hL2 : L.SCR + 12 ≤ L.S0 := by simp only [L, CkxLook.lay]; omega
  have hSL : CLook4.nS L < 2 ^ w := by
    show 0 + 6 < 2 ^ w; omega
  have hnS : CLook4.nS L * 4 = 24 := rfl
  have r1x : ∀ x : Fin (960 + 3), 3 ≤ x.val → setIn r (lookupCmd kq) x = r x := by
    intro x hx; simp only [setIn]; rw [dif_neg (by omega)]
  have hP1 : setIn r (lookupCmd kq) iP = Word.zero w := by rw [r1x iP (by decide)]; exact oP
  have hI1 : setIn r (lookupCmd kq) iI = Word.zero w := by rw [r1x iI (by decide)]; exact oI
  have hF1 : setIn r (lookupCmd kq) iF = Word.zero w := by rw [r1x iF (by decide)]; exact oF
  have hG1 := r1x iGh (by decide); have hJ1 := r1x iJ (by decide); have hG3 := r1x iG (by decide)
  have h0 : setIn r (lookupCmd kq) 0 = one w := by
    cases kq <;> simp [setIn, lookupCmd, one]
  intro y hy
  cases kq with
  | none =>
    have h2 : setIn r (lookupCmd (none : Option (Word w))) 2 = Word.zero w := by
      simp [setIn, lookupCmd]
    rw [CLook4.lookup_none_run L hw h4 hSL M hM hjw hH O _ m h0 h2 hP1 hI1 hF1 hL1 hL2
      f (by rw [hnS]; omega)] at hy
    rw [PMF.mem_support_map_iff] at hy
    obtain ⟨B, -, rfl⟩ := hy
    exact ⟨_, _, _, rfl, regOK_finX _ _ m _ _ _ (hG1.trans oGh) (hJ1.trans oJ) (hG3.trans oG),
      by rw [LT_lengthX]; rfl, LT_addrX j T0 P hPj B⟩
  | some k =>
    have h2 : setIn r (lookupCmd (some k)) 2 = one w := by simp [setIn, lookupCmd, one]
    rw [CLook4.lookup_real_exec L hw h4 hSL M hM hjw hH O _ m h0 h2 hP1 hI1 hF1 hL1
      hL2 f (by rw [hnS]; omega), PMF.support_pure, Set.mem_singleton_iff] at hy
    exact ⟨_, _, _, hy, regOK_finX _ _ m _ _ _ (hG1.trans oGh) (hJ1.trans oJ) (hG3.trans oG),
      by rw [LT_lengthX]; rfl, LT_addrX j T0 P hPj _⟩
end OblivRAMLib2.CkxM
end
section
set_option autoImplicit false
namespace OblivRAMLib2.Retag
open OblivRAM OblivHT OblivHT2 OblivRAMLib OblivRAMLib.TwoChoice OblivRAMLib.CuckooHT
open OblivCircuit (uprob)
variable {w n K : ℕ}
def retag (g : (Fin 3 → Word w) → (Fin 3 → Word w)) (M : Machine w K) : Machine w K where
  step r := match M.step r with
    | .query x nx => .query (g x) nx
    | op => op
theorem run_retag (g : (Fin 3 → Word w) → (Fin 3 → Word w)) (M : Machine w K) (O : Oracle w) :
    ∀ fuel r m, (retag g M).run O fuel r m = M.run (O ∘ g) fuel r m := by
  intro fuel
  induction fuel with
  | zero => intro r m; rfl
  | succ f ih =>
    intro r m
    have hs : (retag g M).step r = match M.step r with
      | .query x nx => .query (g x) nx
      | op => op := rfl
    cases h : M.step r with
    | halt => rw [h] at hs; rw [Machine.run, Machine.run, hs, h]
    | read a nx =>
      rw [h] at hs; rw [Machine.run, Machine.run, hs, h]; simp only [ih]
    | write a v nx =>
      rw [h] at hs; rw [Machine.run, Machine.run, hs, h]; simp only [ih]
    | sample m hm nx =>
      rw [h] at hs; rw [Machine.run, Machine.run, hs, h]; simp only [ih]
    | query x nx =>
      rw [h] at hs; rw [Machine.run, Machine.run, hs, h]; simp only [ih, Function.comp]
def tagF (τ b : ℕ) (x : Fin 3 → Word w) : Fin 3 → Word w :=
  ![x 0, Word.ofNat w (b + if x 1 = Word.zero w then 0 else 1), Word.ofNat w τ]
theorem queriesWithin_retag (τ b : ℕ) (hτ : τ < 2 ^ w) (hb : b + 2 ≤ 2 ^ w) (M : Machine w K) :
    QueriesWithin (retag (tagF τ b) M) τ b 2 := by
  intro r x nx h
  have hs : (retag (tagF τ b) M).step r = match M.step r with
      | .query x nx => .query (tagF τ b x) nx
      | op => op := rfl
  rw [hs] at h
  cases hM : M.step r with
  | query x' nx' =>
    rw [hM] at h
    simp only [Op.query.injEq] at h
    obtain ⟨rfl, -⟩ := h
    have hv : ∀ c, c ≤ 1 → (Word.ofNat w (b + c)).val = b + c :=
      fun c hc => Nat.mod_eq_of_lt (by omega)
    have hτv : (Word.ofNat w τ).val = τ := Nat.mod_eq_of_lt hτ
    simp only [tagF, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons,
      Matrix.tail_cons]
    refine ⟨hτv, ?_, ?_⟩ <;> split_ifs <;> simp only [Matrix.cons_val_zero] <;>
      rw [hv _ (by omega)] <;> omega
  | halt => rw [hM] at h; exact absurd h (by simp)
  | read a nx' => rw [hM] at h; exact absurd h (by simp)
  | write a v nx' => rw [hM] at h; exact absurd h (by simp)
  | sample m hm nx' => rw [hM] at h; exact absurd h (by simp)
theorem tag_inj (τ b : ℕ) (hw : 1 ≤ w) (hb : b + 2 ≤ 2 ^ w) :
    Function.Injective (Sum.elim (fun k => tagF τ b (hp0 k)) (fun k => tagF τ b (hp1 k)) :
      Word w ⊕ Word w → (Fin 3 → Word w)) := by
  have hz : Word.ofNat w 1 ≠ Word.zero w := by
    intro h
    have := congrArg Fin.val h
    simp only [Word.zero, Word.ofNat] at this
    rw [Nat.mod_eq_of_lt (Nat.one_lt_two_pow (by omega))] at this
    exact absurd this (by norm_num)
  have hne : Word.ofNat w (b + 0) ≠ Word.ofNat w (b + 1) := by
    intro h
    have := congrArg Fin.val h
    simp only [Word.ofNat] at this
    rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at this
    omega
  rintro (x | x) (y | y) hxy
  · have := congrFun hxy 0; simp [tagF, hp0] at this; rw [this]
  · have := congrFun hxy 1; simp [tagF, hp0, hp1, hz] at this; exact absurd this hne
  · have := congrFun hxy 1; simp [tagF, hp0, hp1, hz] at this; exact absurd this.symm hne
  · have := congrFun hxy 0; simp [tagF, hp1] at this; rw [this]
def hshT (j τ b : ℕ) (O : Oracle w) (k : Word w) : Fin (2 ^ j) × Fin (2 ^ j) :=
  hsh j (O ∘ tagF τ b) k
theorem hshT_uniform {j : ℕ} (τ b : ℕ) (hw : 1 ≤ w) (hj : j ≤ w) (hb : b + 2 ≤ 2 ^ w) :
    (PMF.uniformOfFintype (Oracle w)).map (hshT j τ b) =
      PMF.uniformOfFintype (Word w → Fin (2 ^ j) × Fin (2 ^ j)) := by
  classical
  apply close_zero_eq
  intro E
  rw [PMF.toOuterMeasure_map_apply]
  have h1 := uniform_prob_eq (α := Oracle w) (fun O => hshT j τ b O ∈ E)
  have h2 := uniform_prob_eq (α := Word w → Fin (2 ^ j) × Fin (2 ^ j)) (fun F => F ∈ E)
  simp only [Set.ofPred_mem_eq] at h2
  have h1' : ((PMF.uniformOfFintype (Oracle w)).toOuterMeasure (hshT j τ b ⁻¹' E)).toReal =
      uprob (fun O => hshT j τ b O ∈ E) := h1
  rw [h1', h2]
  have k1 := uprob_restrict (X := Word w) _ (tag_inj τ b hw hb)
    (fun y => (fun k => (red w j (y (Sum.inl k)), red w j (y (Sum.inr k)))) ∈ E)
  have k2 := uprob_red (ι := Word w ⊕ Word w) hj
    (fun z => (fun k => (z (Sum.inl k), z (Sum.inr k))) ∈ E)
  let e : (Word w ⊕ Word w → Fin (2 ^ j)) ≃ (Word w → Fin (2 ^ j) × Fin (2 ^ j)) :=
    (Equiv.sumArrowEquivProdArrow _ _ _).trans (Equiv.arrowProdEquivProdArrow _ _ _).symm
  have k3 := uprob_equiv e (fun F => F ∈ E)
  have : uprob (fun O => hshT j τ b O ∈ E) =
      uprob (fun F : Word w → Fin (2 ^ j) × Fin (2 ^ j) => F ∈ E) := by
    rw [← k3]
    exact k1.trans k2
  rw [this]; simp
def GoodH {j : ℕ} (s : ℕ) (F : Word w → Fin (2 ^ j) × Fin (2 ^ j)) (I : Fin n → Elem w) : Prop :=
  ∃ asg : Fin n → Option (Fin (2 ^ j)),
    (∀ i k v, I i = some (k, v) → asg i = none ∨ asg i = some (F k).1 ∨ asg i = some (F k).2) ∧
    (∀ i i', asg i ≠ none → asg i = asg i' → i = i') ∧
    (Finset.univ.filter fun i => I i ≠ none ∧ asg i = none).card ≤ s
theorem goodC_tag_prob (hw : 1 ≤ w) {j s : ℕ} (hj : j ≤ w) (τ b : ℕ) (hb : b + 2 ≤ 2 ^ w)
    (I : Fin n → Elem w) :
    ((PMF.uniformOfFintype (Oracle w)).toOuterMeasure {O | ¬ GoodC j s (O ∘ tagF τ b) I}).toReal =
      ((PMF.uniformOfFintype (Oracle w)).toOuterMeasure {O | ¬ GoodC j s O I}).toReal := by
  have e1 : {O : Oracle w | ¬ GoodC j s (O ∘ tagF τ b) I} =
      hshT j τ b ⁻¹' {F | ¬ GoodH s F I} := rfl
  have e2 : {O : Oracle w | ¬ GoodC j s O I} = hsh j ⁻¹' {F | ¬ GoodH s F I} := rfl
  rw [e1, e2, ← PMF.toOuterMeasure_map_apply, ← PMF.toOuterMeasure_map_apply,
    hshT_uniform τ b hw hj hb, hsh_uniform hw hj]
open OblivRAMLib2.SecX
theorem realLookupsX_retag {m₁ m₂ : ℕ} (g : (Fin 3 → Word w) → (Fin 3 → Word w)) (M : Machine w K)
    (fuel : ℕ) (O : Oracle w) (a : OblivHT.Adversary w n) (S₁ : Fin m₁ → Elem w)
    (S₂ : Fin m₂ → Elem w) : ∀ T r m h,
    realLookupsX (retag g M) fuel O a S₁ S₂ T r m h = realLookupsX M fuel (O ∘ g) a S₁ S₂ T r m h := by
  intro T
  induction T with
  | zero => intro r m h; rfl
  | succ T ih =>
    intro r m h
    simp only [realLookupsX, run_retag]
    congr 1; funext x
    rcases x with _ | ⟨r', m', tr⟩
    · rfl
    · exact ih _ _ _
theorem realWithX_retag {m₁ m₂ : ℕ} (g : (Fin 3 → Word w) → (Fin 3 → Word w)) (M : Machine w K)
    (fuel : ℕ) (O : Oracle w) (a : OblivHT.Adversary w n) (T : ℕ) (π : Equiv.Perm (Fin n)) :
    realWithX m₁ m₂ (retag g M) fuel O a T π = realWithX m₁ m₂ M fuel (O ∘ g) a T π := by
  unfold realWithX
  simp only [run_retag, realLookupsX_retag]
theorem htCostX_retag {m₁ m₂ : ℕ} (g : (Fin 3 → Word w) → (Fin 3 → Word w)) (M : Machine w K)
    (fuel : ℕ) (Cb Cl Ce : ℝ) (Sp : ℕ) (h : HTCostX n m₁ m₂ M fuel Cb Cl Ce Sp) :
    HTCostX n m₁ m₂ (retag g M) fuel Cb Cl Ce Sp := by
  intro O a T π x hx
  rw [realWithX_retag] at hx
  exact h (O ∘ g) a T π x hx
end OblivRAMLib2.Retag
end
section
set_option autoImplicit false
namespace SmallX.CB
open OblivRAM OblivRAMLib PerfORAM SmallX.EmbedR960 OblivRAMLib2 OblivHT OblivHT2
open OblivRAMLib2.Retag
variable {w : ℕ}
theorem lookup_costMX (P : BM.BP w) (n aC bA : ℕ) (c1 c2 : Circ w) (hw : 5 ≤ w) (hjw : P.j ≤ w)
    (hj1 : 1 ≤ P.j) (f : ℕ) (hf : 28 < f) (O : Oracle w) (r : Rg w) (mem : Mem w)
    (x : Fin 3 → Word w) (hx : CkxM.LCmd x) (hR : CkxMach.RegOK r) :
    ∀ y ∈ ((EX.MX P (CkxLook.lay P.j P.T0 (2 ^ P.j / 2) 0) n aC bA c1 c2).run O f (setIn r x)
        mem).support,
      ∃ r' m' t, y = some (r', m', t) ∧ CkxMach.RegOK r' ∧ t.length = 24 ∧
        ∀ e ∈ t, e.2 < P.T0 + 4 * (6 * (2 ^ P.j / 2) + 3) := by
  have hw4 : 4 ≤ w := by omega
  have hw2 : 2 ≤ w := by omega
  have h4 : 4 < 2 ^ w := lt_of_lt_of_le (by norm_num) (Nat.pow_le_pow_right (by norm_num) hw)
  have h6 : 6 < 2 ^ w := lt_of_lt_of_le (by norm_num) (Nat.pow_le_pow_right (by norm_num) hw)
  have hPj : 2 * (2 ^ P.j / 2) = 2 ^ P.j := by
    have : 2 ^ P.j = 2 * 2 ^ (P.j - 1) := by rw [← pow_succ']; congr 1; omega
    rw [this]; omega
  set Ly := CkxLook.lay P.j P.T0 (2 ^ P.j / 2) 0
  set M := EX.MX P Ly n aC bA c1 c2
  have hM : ∀ r : Rg w, r 0 = ScanHT2.one w → r 2 ≠ CLook4.four w → r 2 ≠ ScanHT2.two w →
      M.step r = CLook4.lstep Ly r :=
    fun r h0 h2 h2' => EX.selX_L P Ly n aC bA c1 c2 hw4 r h0 h2 h2'
  have hH : ∀ r : Rg w, r 2 = CLook4.four w → M.step r = .halt :=
    fun r h2 => BM.sel_H P _ r h2
  have base := CkxM.lookup_costX0 P.j P.T0 (2 ^ P.j / 2) hw2 h4 h6 hjw hPj M hM hH
  rcases hx with rfl | ⟨k, c, hc, rfl⟩
  · exact base f (by omega) O r mem none hR
  · rcases hc with rfl | rfl
    · exact base f (by omega) O r mem (some k) hR
    · have hs : M.step (setIn r ![Word.ofNat w 1, k, Word.ofNat w 2]) =
          .sample 1 Nat.one_pos (fun _ => CkxM.normL (setIn r ![Word.ofNat w 1, k, Word.ofNat w 2])) :=
        EX.selX_N P Ly n aC bA c1 c2 hw4 _ (by simp [setIn, ScanHT2.one]) (by simp [setIn, ScanHT2.two])
      have hn : CkxM.normL (setIn r ![Word.ofNat w 1, k, Word.ofNat w 2]) =
          setIn r (lookupCmd (some k)) := by
        funext i
        by_cases hi : i = 2
        · subst hi; simp [CkxM.normL, setIn, lookupCmd, ScanHT2.one]
        · simp only [CkxM.normL, Function.update_of_ne hi, setIn]
          split_ifs with h
          · have hv : (i : ℕ) ≠ 2 := fun e => hi (Fin.ext e)
            rcases (show (i : ℕ) = 0 ∨ (i : ℕ) = 1 by omega) with e | e
            · rw [show (⟨i, h⟩ : Fin 3) = 0 from Fin.ext e]; rfl
            · rw [show (⟨i, h⟩ : Fin 3) = 1 from Fin.ext e]; rfl
          · rfl
      rw [show f = (f - 1) + 1 by omega, Machine.run_succ_skip _ _ _ _ _ hs, hn]
      exact base (f - 1) (by omega) O r mem (some k) hR
section retag
variable {n K : ℕ}
theorem specB_retag {fuel j m₁ L : ℕ} (g : (Fin 3 → Word w) → (Fin 3 → Word w)) (M : Machine w K)
    {H : Oracle w → Word w → Bins j} {Λ₁ : Type} [instFΛ : Fintype Λ₁] [instNΛ : Nonempty Λ₁]
    {act : Equiv.Perm (Fin n) → Equiv.Perm Λ₁}
    {lay : (Fin n → Option (Bins j)) → Λ₁ → Fin L → Option (Fin n)}
    {stp : (Fin n → Option (Bins j)) → Λ₁ → Fin m₁ → Option (Fin n)}
    {ν : PMF Trace} {θ : (Fin L → Bool) → List Bool → Fin n → Option (Fin L)}
    {Rep : Oracle w → (Fin L → Option (Fin n)) → (Fin n → Elem w) → Regs w K → Mem w → Prop}
    {Good : Oracle w → (Fin n → Elem w) → Prop} {te : Trace} {LT : Bins j → Trace}
    (S : SpecB M fuel j m₁ L H Λ₁ act lay stp ν θ Rep Good te LT) :
    SpecB (retag g M) fuel j m₁ L (fun O => H (O ∘ g)) Λ₁ act lay stp ν θ (fun O => Rep (O ∘ g))
      (fun O => Good (O ∘ g)) te LT where
  valid := S.valid
  equiv := S.equiv
  theta := S.theta
  build O I hD hG := by
    obtain ⟨μ, h1, h2, h3⟩ := S.build (O ∘ g) I hD hG
    exact ⟨μ, by simp only [run_retag]; exact h1, h2, h3⟩
  lookup O ℓ X r m k c hc hR := by
    obtain ⟨r', m', h1, h2, h3⟩ := S.lookup (O ∘ g) ℓ X r m k c hc hR
    exact ⟨r', m', by rw [run_retag]; exact h1, h2, h3⟩
  lookupNone O ℓ X r m hR := by
    obtain ⟨f, h1, h2⟩ := S.lookupNone (O ∘ g) ℓ X r m hR
    exact ⟨f, by rw [run_retag]; exact h1, h2⟩
  extract O ℓ X r m hR := by
    obtain ⟨f, h1, h2⟩ := S.extract (O ∘ g) ℓ X r m hR
    exact ⟨f, by rw [run_retag]; exact h1, h2⟩
end retag
end SmallX.CB
end
section
set_option autoImplicit false
namespace SmallX.CB
open OblivRAM OblivRAMLib PerfORAM SmallX.EmbedR960 OblivRAMLib2 OblivHT OblivHT2
open OblivCircuit (Circuit)
variable {w : ℕ}
def Res8 (c : Circ w) (C Sp : ℕ) : Prop :=
  Circuit.MaxArity c 8 ∧ Circuit.MaxSample c (2 ^ w) ∧ Circuit.cost c ≤ C ∧ c.length ≤ C ∧
    AddrLt c Sp
theorem cost_app (c₁ c₂ : Circ w) : Circuit.cost (c₁ ++ c₂) = Circuit.cost c₁ + Circuit.cost c₂ := by
  simp [Circuit.cost, List.map_append, List.sum_append]
theorem res8_append {c₁ c₂ : Circ w} {C₁ C₂ Sp : ℕ} (h₁ : Res8 c₁ C₁ Sp) (h₂ : Res8 c₂ C₂ Sp) :
    Res8 (c₁ ++ c₂) (C₁ + C₂) Sp := by
  refine ⟨fun g hg => ?_, fun g hg => ?_, ?_, ?_, addr_append h₁.2.2.2.2 h₂.2.2.2.2⟩
  · rcases List.mem_append.1 hg with hg | hg
    · exact h₁.1 g hg
    · exact h₂.1 g hg
  · rcases List.mem_append.1 hg with hg | hg
    · exact h₁.2.1 g hg
    · exact h₂.2.1 g hg
  · rw [cost_app]; exact Nat.add_le_add h₁.2.2.1 h₂.2.2.1
  · rw [List.length_append]; exact Nat.add_le_add h₁.2.2.2.1 h₂.2.2.2.1
theorem res8_mono {c : Circ w} {C C' Sp Sp' : ℕ} (h : Res8 c C Sp) (hC : C ≤ C') (hS : Sp ≤ Sp') :
    Res8 c C' Sp' :=
  ⟨h.1, h.2.1, le_trans h.2.2.1 hC, le_trans h.2.2.2.1 hC, addr_mono h.2.2.2.2 hS⟩
theorem res8_prune {c : Circ w} {C Sp : ℕ} (h1 : Circuit.MaxArity c 8)
    (h2 : Circuit.MaxSample c (2 ^ w)) (h3 : Circuit.cost c ≤ C) (h4 : AddrLt c Sp) :
    Res8 (PerfORAM.prune c) C Sp :=
  ⟨fun g hg => h1 g (mem_prune hg), fun g hg => h2 g (mem_prune hg), by rw [prune_cost]; exact h3,
    le_trans (prune_length c) h3, fun g hg => h4 g (mem_prune hg)⟩
theorem res8_place (c0 : Circ w) (m B S Q : ℕ) (hd : S + m ≤ Q) (hB : Circuit.cost c0 ≤ B)
    (hK : Circuit.MaxArity c0 8) (hM : Circuit.MaxSample c0 (2 ^ w)) :
    Res8 (PerfORAM.prune (PPlace.placeC c0 m B S Q (Or.inl hd))) (2 * B) (Q + B) := by
  obtain ⟨a1, a2, a3, -, a5⟩ := PPlace.placeC_res c0 m B S Q (Or.inl hd) hB 8 (2 ^ w) hK (by norm_num) hM
    Nat.one_le_two_pow
  exact res8_prune a1 a2 a3 (fun g hg i => by rcases a5 g hg i with h | h <;> omega)
theorem res8_copy (ps : List OptShuffleAux.CP) (Sp : ℕ) (h : ∀ p ∈ ps, p.1.1 < Sp ∧ p.1.2 < Sp) :
    Res8 (OptShuffleAux.copyC ps : Circ w) (2 * ps.length) Sp := by
  refine ⟨fun g hg => le_trans (OptShuffleAux.copyC_arity ps g hg) (by norm_num),
    fun g hg => by rw [OptShuffleAux.copyC_det ps g hg]; exact Nat.one_le_two_pow,
    le_of_eq (OptShuffleAux.copyC_cost ps), by simp [OptShuffleAux.copyC]; omega, ?_⟩
  intro g hg i
  simp only [OptShuffleAux.copyC, List.mem_map] at hg
  obtain ⟨p, hp, rfl⟩ := hg
  fin_cases i
  · exact (h p hp).1
  · exact (h p hp).2
theorem res8_fill (lo len Sp : ℕ) (z : Word w) (h : lo + len ≤ Sp) : Res8 (Circ.fillC lo len z) len Sp := by
  refine ⟨fun g hg => le_trans (Circ.fillC_arity lo len z g hg) (by norm_num),
    fun g hg => by rw [Circ.fillC_det lo len z g hg]; exact Nat.one_le_two_pow,
    le_of_eq (Circ.fillC_cost lo len z), by simp [Circ.fillC], fun g hg i => ?_⟩
  have := Circ.fillC_addr lo len z g hg i; omega
theorem circOK_of {c : Circ w} {C Sp : ℕ} (h : Res8 c C Sp) (hC : C < 2 ^ w * 2 ^ w)
    (hw : 5 ≤ w) : BM.CircOK c := by
  have h32 : 32 ≤ 2 ^ w := le_trans (by norm_num) (Nat.pow_le_pow_right (by norm_num) hw)
  refine ⟨lt_of_le_of_lt h.2.2.2.1 hC, fun g hg => le_trans (h.1 g hg) (by norm_num), h.2.1,
    fun g hg => ?_⟩
  have := h.1 g hg; omega
theorem cpL_length (m Zb : ℕ) : (BM.cpL m Zb).length ≤ m := by
  unfold BM.cpL
  exact le_trans (List.length_filterMap_le _ _) (by simp)
theorem res8_c1 (hdist : OptShuffleAux.DistStmt) (n K Zb QW BW : ℕ) (hZ : 3 * n ≤ Zb) (hZ0 : 0 < Zb)
    (hd : Zb + 3 * (n + (2 ^ K - n)) ≤ QW) (hB : Circuit.cost (BM.c0I hdist w n K) ≤ BW)
    (hNw : n + (2 ^ K - n) < 2 ^ w) :
    Res8 (BM.c1C (w := w) hdist n K Zb QW BW) (6 * n + 2 * BW) (QW + BW) := by
  unfold BM.c1C
  rw [dif_pos hd]
  obtain ⟨s1, s2, -, -⟩ := BM.c0I_spec hdist n K hNw
  refine res8_append (res8_mono (res8_copy (BM.cpL (3 * n) Zb) (QW + BW) ?_) ?_ le_rfl)
    (res8_place _ _ _ _ _ hd hB s1 s2)
  · intro p hp
    obtain ⟨a, ha, hpa⟩ := (BM.mem_cpL (3 * n) Zb hZ0 p).1 hp
    rw [hpa]; simp only; omega
  · have := cpL_length (3 * n) Zb; omega
theorem res8_c3 (hdist : OptShuffleAux.DistStmt) (m₁ SB QW BW : ℕ) (hd : SB + 3 * m₁ ≤ QW)
    (hB : Circuit.cost (BM.c0R hdist w m₁) ≤ BW) (hm : m₁ < 2 ^ w) :
    Res8 (BM.c3C (w := w) hdist m₁ SB QW BW) (2 * BW) (QW + BW) := by
  unfold BM.c3C
  rw [dif_pos hd]
  obtain ⟨s1, s2, -, -⟩ := BM.c0R_spec hdist m₁ hm
  exact res8_place _ _ _ _ _ hd hB s1 s2
def C2 (β K R : ℕ) : ℕ :=
  2 * 2 ^ (K + 1 - β) * (K + 1) ^ 3 + 2 ^ (K + 1 - β) + (21 * R * PGCost.uU β (K + 1) +
    62 * PGCost.uU β (K + 1))
theorem res8_c2 (z β K Hb R S0 : ℕ) (hH : 0 < Hb) (hβ1 : 1 ≤ β) (hβK : β ≤ K + 1)
    (hs : K * 2 ^ (β - 1) ≤ w) :
    Res8 (BM.c2C z β K (Hb - 1) Hb R S0 : Circ w) (C2 β K R) (Hb + 2 ^ (K + 1)) := by
  have h : Hb - 1 < Hb := by omega
  unfold BM.c2C BM.pfC BM.gCx
  rw [dif_pos h, dif_pos h]
  obtain ⟨o1, o2, o3⟩ := PDbl.orp_res (w := w) z β K Hb (Hb - 1) (BM.hsc_of h) hβ1 hβK
  have gr := PGCost.gC_res (w := w) z β K Hb (Hb - 1) (BM.hsc_of h) hβK R S0
  have hAok : ∀ c : Circ w, PORP.AddrOK β (Hb - 1) Hb (K + 1) c → AddrLt c (Hb + 2 ^ (K + 1)) := by
    intro c hc g hg i
    rcases hc g hg i with e | ⟨u, hu, e⟩
    · rw [e]; have := Nat.two_pow_pos (K + 1); omega
    · rw [e]
      have : u ≤ u * 2 ^ β := Nat.le_mul_of_pos_right u (Nat.two_pow_pos β)
      omega
  have hall : ∀ g ∈ (PORP.porpC (2 * (z * 8)) (β - 1) (Hb - 1) K Hb (BM.hsc_of h) ++
      PDbl.fld0C z β K Hb ++ PGPipe.gC z β K Hb (Hb - 1) (BM.hsc_of h) R S0 : Circ w),
      g.k ≤ 8 ∧ g.m ≤ 2 ^ w := by
    intro g hg
    rcases List.mem_append.1 hg with hg | hg
    · refine ⟨le_trans (o1 g hg).1 (by norm_num), le_trans (o1 g hg).2
        (Nat.pow_le_pow_right (by norm_num) hs)⟩
    · exact ⟨le_trans (gr.2.1 _ hg) (by norm_num), by rw [gr.1 _ hg]; exact Nat.one_le_two_pow⟩
  refine res8_prune (fun g hg => (hall g hg).1) (fun g hg => (hall g hg).2) ?_ ?_
  · rw [cost_app]
    unfold C2
    exact Nat.add_le_add o3 gr.2.2.2
  · exact addr_append (hAok _ o2) (hAok _ gr.2.2.1)
section pass
open OptCompactLib OblivRAMLib.CExt
theorem addr_passC' (gs : List (CG (Word w))) {B : ℕ}
    (h : ∀ g ∈ gs, g.t < B ∧ ∀ a ∈ g.src, a < B) : AddrLt (passC gs) B := by
  intro g hg i
  simp only [passC, seqC, List.mem_flatten, List.mem_map] at hg
  obtain ⟨c, ⟨q, hq, rfl⟩, hg⟩ := hg
  unfold cellC at hg
  simp only [opC, List.mem_singleton] at hg
  subst hg
  have key : ∀ a ∈ (q.t :: q.src).dedup, a < B := by
    intro a ha
    rcases List.mem_cons.1 (List.mem_dedup.1 ha) with e | e
    · rw [e]; exact (h q hq).1
    · exact (h q hq).2 _ e
  exact key _ (List.get_mem _ i)
end pass
theorem res8_cE1 (L T0 aC Sp : ℕ) (h1 : T0 + 4 * L ≤ Sp) (h2 : aC < Sp) :
    Res8 (EX.cE1 (w := w) L T0 aC) (2 * L) Sp := by
  unfold EX.cE1
  have hc := CkShrink.cost_accC (w := w) aC (fun t => T0 + 4 * t) CkShrink.cntF L
  refine ⟨CkShrink.arity_accC _ _ _ _,
    fun g hg => by rw [CkShrink.det_accC _ _ _ _ g hg]; exact Nat.one_le_two_pow, hc,
    le_trans (CkPos.length_le_cost _ (CkPos.pos_passC _)) hc, ?_⟩
  have := addr_passC' ((List.range L).map (CkShrink.accG (w := w) aC (fun t => T0 + 4 * t)
    CkShrink.cntF)) (B := Sp) (fun g hg => by
      obtain ⟨t, ht, rfl⟩ := List.mem_map.1 hg
      simp only [CkShrink.accG, List.mem_singleton, forall_eq]
      have := List.mem_range.1 ht
      exact ⟨h2, by omega⟩)
  exact this
theorem cpE_length (n T0 : ℕ) : (EX.cpE n T0).length ≤ 3 * n := by
  unfold EX.cpE
  exact le_trans (List.length_filterMap_le _ _) (by simp)
theorem res8_cE2 (hdist : OptShuffleAux.DistStmt) (n L T0 QW BW : ℕ) (hL : L < 2 ^ w)
    (hnL : n ≤ L) (hT : 3 * n ≤ T0) (hQ : T0 + (4 * L + L) ≤ QW) (hB : 2 ^ 1000 * 4 * L ≤ BW) :
    Res8 (EX.cE2 (w := w) hdist n L T0 QW BW) (BW + L + 2 * BW + 6 * n) (QW + BW) := by
  unfold EX.cE2
  rw [dif_pos hQ]
  obtain ⟨s1, s2, s3, -⟩ := EX.c0D_spec hdist L hL
  have hp := res8_place (EX.c0D hdist w L) (4 * L + L) BW T0 QW hQ (le_trans s3 hB) s2
    (fun g hg => by rw [s1 g hg]; exact Nat.one_le_two_pow)
  have hc := res8_copy (w := w) (EX.cpE n T0) (QW + BW) (by
    intro p hp
    obtain ⟨a, ha, hpa⟩ := (EX.mem_cpE n T0 hT p).1 hp
    rw [hpa]; simp only [EX.srcE]; omega)
  have hcl := cpE_length n T0
  refine res8_mono (res8_append (res8_fill _ _ _ _ le_rfl) (res8_append
    (res8_fill _ _ (QW + BW) _ (by omega)) (res8_append hp hc))) ?_ le_rfl
  omega
end SmallX.CB
end
section
set_option autoImplicit false
namespace SmallX.CB
theorem cube_lt : ∀ k : ℕ, (k + 4) ^ 3 < 2 ^ (k + 14)
  | 0 => by norm_num
  | k + 1 => by
    have ih := cube_lt k
    have e : (k + 1 + 4) ^ 3 + (k ^ 3 + 9 * k ^ 2 + 21 * k + 3) = 2 * (k + 4) ^ 3 := by ring
    have h2 : (k + 1 + 4) ^ 3 ≤ 2 * (k + 4) ^ 3 := by omega
    rw [show k + 1 + 14 = (k + 14) + 1 by omega, pow_succ 2 (k + 14)]
    omega
theorem cube_lt' (X : ℕ) : X ^ 3 < 2 ^ (X + 14) := by
  have h := cube_lt X
  calc X ^ 3 ≤ (X + 4) ^ 3 := Nat.pow_le_pow_left (by omega) 3
    _ < 2 ^ (X + 14) := h
noncomputable def βOf (w K z : ℕ) : ℕ := min (K + 1) (Nat.log 2 (w / (z * 8)))
theorem βOf_le (w K z : ℕ) : βOf w K z ≤ K + 1 := min_le_left _ _
theorem βOf_pos (w K z : ℕ) (hz : 1 ≤ z) (hw : 16 * z ≤ w) : 1 ≤ βOf w K z := by
  unfold βOf
  refine le_min (by omega) ?_
  have h2 : 2 ≤ w / (z * 8) := (Nat.le_div_iff_mul_le (by omega)).2 (by omega)
  exact Nat.le_log_of_pow_le (by norm_num) (by simpa using h2)
theorem βOf_bw (w K z : ℕ) (hz : 1 ≤ z) (hw : 16 * z ≤ w) : z * 8 * 2 ^ βOf w K z ≤ w := by
  have h2 : 2 ≤ w / (z * 8) := (Nat.le_div_iff_mul_le (by omega)).2 (by omega)
  have h1 : 2 ^ βOf w K z ≤ w / (z * 8) :=
    le_trans (Nat.pow_le_pow_right (by norm_num) (min_le_right _ _))
      (Nat.pow_log_le_self 2 (by omega))
  calc z * 8 * 2 ^ βOf w K z ≤ z * 8 * (w / (z * 8)) := Nat.mul_le_mul_left _ h1
    _ ≤ w := Nat.mul_div_le w (z * 8)
theorem unit_bound (n c w : ℕ) (hc : 1089 ≤ c) (hn : 2 ^ (c - 1) < n) (hw : (c + 1) ^ 4 ≤ w) :
    2 ^ (c + 7 + 1 - βOf w (c + 7) (c + 9)) * (c + 7 + 2) ^ 3 ≤ 2 ^ 30 * n := by
  have hX8 : c + 9 ≤ 2 * (c + 1) := by omega
  have e9 : 2 ^ (c + 8) = 2 ^ 9 * 2 ^ (c - 1) := by rw [← pow_add]; congr 1; omega
  have hcube : (c + 9) ^ 3 ≤ 8 * (c + 1) ^ 3 := by
    calc (c + 9) ^ 3 ≤ (2 * (c + 1)) ^ 3 := Nat.pow_le_pow_left hX8 3
      _ = 8 * (c + 1) ^ 3 := by ring
  have hquart : (c + 9) ^ 4 ≤ 16 * (c + 1) ^ 4 := by
    calc (c + 9) ^ 4 ≤ (2 * (c + 1)) ^ 4 := Nat.pow_le_pow_left hX8 4
      _ = 16 * (c + 1) ^ 4 := by ring
  rw [show c + 7 + 2 = c + 9 by omega, show c + 7 + 1 = c + 8 by omega]
  unfold βOf
  rw [show c + 7 + 1 = c + 8 by omega]
  set L := Nat.log 2 (w / ((c + 9) * 8)) with hL
  rcases le_total (c + 8) L with h | h
  · rw [min_eq_left h, Nat.sub_self, pow_zero, one_mul]
    have h1 := cube_lt' (c + 1)
    have e : 2 ^ (c + 1 + 14) = 2 ^ 16 * 2 ^ (c - 1) := by rw [← pow_add]; congr 1; omega
    rw [e] at h1
    have : 2 ^ 16 * 2 ^ (c - 1) ≤ 2 ^ 16 * n := Nat.mul_le_mul_left _ hn.le
    omega
  · rw [min_eq_right h]
    have hlt : w / ((c + 9) * 8) < 2 ^ (L + 1) := by
      rw [hL]; exact Nat.lt_pow_succ_log_self (by norm_num) _
    have hw2 : w < 2 ^ (L + 1) * ((c + 9) * 8) := (Nat.div_lt_iff_lt_mul (by positivity)).1 hlt
    have eE : 2 ^ (c + 8 - L) * 2 ^ (L + 1) = 2 * 2 ^ (c + 8) := by
      rw [← pow_add, ← pow_succ']; congr 1; omega
    have hX4 : 0 < (c + 1) ^ 4 := by positivity
    refine Nat.le_of_mul_le_mul_right ?_ hX4
    calc 2 ^ (c + 8 - L) * (c + 9) ^ 3 * (c + 1) ^ 4 ≤ 2 ^ (c + 8 - L) * (c + 9) ^ 3 * w :=
          Nat.mul_le_mul_left _ hw
      _ ≤ 2 ^ (c + 8 - L) * (c + 9) ^ 3 * (2 ^ (L + 1) * ((c + 9) * 8)) :=
          Nat.mul_le_mul_left _ hw2.le
      _ = 16 * (c + 9) ^ 4 * 2 ^ (c + 8) := by
          have : 2 ^ (c + 8 - L) * (c + 9) ^ 3 * (2 ^ (L + 1) * ((c + 9) * 8)) =
              (2 ^ (c + 8 - L) * 2 ^ (L + 1)) * ((c + 9) ^ 3 * (c + 9) * 8) := by ring
          rw [this, eE]; ring
      _ ≤ 16 * (16 * (c + 1) ^ 4) * (2 ^ 9 * n) := by
          rw [e9]
          exact Nat.mul_le_mul (Nat.mul_le_mul_left _ hquart) (Nat.mul_le_mul_left _ hn.le)
      _ ≤ 2 ^ 30 * n * (c + 1) ^ 4 := by
          have : 16 * (16 * (c + 1) ^ 4) * (2 ^ 9 * n) = 2 ^ 17 * n * (c + 1) ^ 4 := by ring
          rw [this]
          exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (by norm_num))
end SmallX.CB
end
section
set_option autoImplicit false
namespace OblivRAMLib2.Lift
open OblivRAM OblivHT OblivHT2 OblivRAMLib
variable {w n K : ℕ}
def liftO {m₁ m₂ : ℕ} : Option (Outcome w n) → Option (OutcomeX w n m₁ m₂)
  | none => none
  | some (tb, h, out, te) => some (tb, fun _ => none, fun _ => none, h, out, te)
theorem findKey_nones {m : ℕ} (k : Word w) : findKey (fun _ : Fin m => (none : Elem w)) k = none := by
  unfold findKey; rw [dif_neg]; rintro ⟨i, v, h⟩; simp at h
theorem lookupCmdX_nones {m₁ m₂ : ℕ} (q : Option (Word w)) :
    lookupCmdX (fun _ : Fin m₁ => (none : Elem w)) (fun _ : Fin m₂ => (none : Elem w)) q =
      lookupCmd q := by
  cases q with
  | none => rfl
  | some k => simp [lookupCmdX, findKey_nones]
theorem combAnswer_nones {m₁ m₂ : ℕ} (q x : Option (Word w)) :
    combAnswer (fun _ : Fin m₁ => (none : Elem w)) (fun _ : Fin m₂ => (none : Elem w)) q x = x := by
  cases q with
  | none => rfl
  | some k => simp [combAnswer, findKey_nones]
theorem realLookupsX_nones {m₁ m₂ : ℕ} (M : Machine w K) (fuel : ℕ) (O : Oracle w)
    (a : OblivHT.Adversary w n) : ∀ T r mem h,
    realLookupsX M fuel O a (fun _ : Fin m₁ => (none : Elem w)) (fun _ : Fin m₂ => none) T r mem h =
      realLookups M fuel O a T r mem h := by
  intro T
  induction T with
  | zero => intro r mem h; rfl
  | succ T ih =>
    intro r mem h
    simp only [realLookupsX, realLookups, lookupCmdX_nones, combAnswer_nones]
    congr 1; funext x
    rcases x with _ | ⟨r', mem', tr⟩
    · rfl
    · exact ih _ _ _
def NoStash (m₁ m₂ : ℕ) (M : Machine w K) (fuel : ℕ) : Prop :=
  ∀ (O : Oracle w) (I : Fin n → Elem w) (x : Regs w K × Mem w × Trace),
    some x ∈ (M.run O fuel (setIn (fun _ => Word.zero w) buildCmd) (loadArr I)).support →
      readArrAt (3 * n) m₁ x.2.1 = (fun _ => none) ∧
        readArrAt (3 * n + 3 * m₁) m₂ x.2.1 = (fun _ => none)
theorem realWithX_lift {m₁ m₂ : ℕ} (M : Machine w K) (fuel : ℕ) (hz : NoStash (n := n) m₁ m₂ M fuel)
    (O : Oracle w) (a : OblivHT.Adversary w n) (T : ℕ) (π : Equiv.Perm (Fin n)) :
    realWithX m₁ m₂ M fuel O a T π = (realWith M fuel O a T π).map liftO := by
  unfold realWithX realWith
  rw [PMF.map_bind]
  apply TwoChoice.bind_congr_support
  rintro (_ | ⟨r1, mem1, tb⟩) hx
  · simp [PMF.pure_map, liftO]
  · obtain ⟨h1, h2⟩ := hz O (a.input ∘ π) (r1, mem1, tb) hx
    simp only [h1, h2, realLookupsX_nones, PMF.map_bind]
    congr 1; funext y
    rcases y with _ | ⟨r2, mem2, h⟩
    · simp [PMF.pure_map, liftO]
    · simp only [PMF.map_comp]
      congr 1; funext z
      rcases z with _ | ⟨_, mem3, te⟩ <;> rfl
theorem close_map {α β : Type*} {p q : PMF α} {ε : ℝ} (f : α → β) (h : Close p q ε) :
    Close (p.map f) (q.map f) ε := by
  intro E
  rw [PMF.toOuterMeasure_map_apply, PMF.toOuterMeasure_map_apply]
  exact h _
noncomputable def kap0 (m₁ m₂ : ℕ) : StashKernel w n m₁ m₂ := fun _ _ _ _ => PMF.pure (fun _ => none, fun _ => none)
theorem kap0_ok (m₁ m₂ : ℕ) : KernelOK (kap0 (w := w) (n := n) m₁ m₂) := by
  intro I Q tb h f hf
  simp only [kap0, PMF.support_pure, Set.mem_singleton_iff] at hf
  subst hf
  refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> intros <;> simp_all
theorem idealExpX_kap0 {m₁ m₂ : ℕ} (Sim : ℕ → PMF (List Trace)) (a : OblivHT.Adversary w n)
    (T : ℕ) : idealExpX m₁ m₂ Sim (kap0 m₁ m₂) a T = (OblivHT.idealExp Sim a T).map liftO := by
  unfold idealExpX OblivHT.idealExp kap0
  rw [PMF.map_bind]
  congr 1; funext S
  rw [PMF.pure_bind]
  rw [OblivRAMLib.bind_const_eq _ _ _ (fun σ₁ => OblivRAMLib.bind_const_eq _ _
    ((PMF.uniformOfFintype (Equiv.Perm (Fin n))).map fun σ : Equiv.Perm (Fin n) =>
      (some ((S.getD 0 []), (fun _ => none), (fun _ => none),
        idealLookups a (fun i => S.getD i []) T [],
        unvisited a.input (queried a (idealLookups a (fun i => S.getD i []) T [])) ∘ ⇑σ,
        S.getD (T + 1) []) : Option (OutcomeX w n m₁ m₂))) (fun σ₂ => ?_))]
  · have hc : (do let a ← PMF.uniformOfFintype (Equiv.Perm (Fin n)); pure ⇑a :
        PMF (Fin n → Fin n)) = (PMF.uniformOfFintype (Equiv.Perm (Fin n))).map
          (fun a : Equiv.Perm (Fin n) => ⇑a) := PMF.bind_pure_comp _ _
    rw [hc, PMF.map_comp, PMF.map_comp]
    rfl
  · congr 1; funext σ
    have hP : ∀ i : Fin n, ¬ (Placed (fun _ : Fin m₁ => (none : Option (Fin n))) i ∨
        Placed (fun _ : Fin m₂ => (none : Option (Fin n))) i) := by
      rintro i (⟨p, hp⟩ | ⟨p, hp⟩) <;> simp at hp
    simp only [hP, if_false]
    rfl
theorem secureX_of_secure {m₁ m₂ : ℕ} (M : Machine w K) (fuel : ℕ) (ε : ℝ)
    (hz : NoStash (n := n) m₁ m₂ M fuel) (h : HTSecure n M fuel ε) :
    HTSecureX n m₁ m₂ M fuel ε := by
  obtain ⟨Sim, hS⟩ := h
  refine ⟨Sim, kap0 m₁ m₂, kap0_ok m₁ m₂, fun a T ha => ?_⟩
  have hr : realExpX m₁ m₂ M fuel a T = (OblivHT.realExp M fuel a T).map liftO := by
    unfold realExpX OblivHT.realExp
    simp only [PMF.map_bind, realWithX_lift M fuel hz]
  rw [hr, idealExpX_kap0]
  exact close_map _ (hS a T ha)
theorem costX_of_cost {m₁ m₂ : ℕ} (M : Machine w K) (fuel : ℕ) (Cb Cl Ce : ℝ) (Sp : ℕ)
    (hz : NoStash (n := n) m₁ m₂ M fuel) (h : HTCost n M fuel Cb Cl Ce)
    (hsp : ∀ (O : Oracle w) (a : OblivHT.Adversary w n) (T : ℕ) (π : Equiv.Perm (Fin n))
      (x : Outcome w n), some x ∈ (realWith M fuel O a T π).support →
        ∀ e ∈ x.1 ++ x.2.1.flatMap (fun p => p.2) ++ x.2.2.2, e.2 < Sp) :
    HTCostX n m₁ m₂ M fuel Cb Cl Ce Sp := by
  intro O a T π x hx
  rw [realWithX_lift M fuel hz, PMF.support_map] at hx
  obtain ⟨y, hy, hyx⟩ := hx
  rcases y with _ | ⟨tb, hh, out, te⟩
  · exact absurd hyx (by simp [liftO])
  · simp only [liftO, Option.some.injEq] at hyx
    subst hyx
    obtain ⟨c1, c2, c3⟩ := h O a T π _ hy
    exact ⟨c1, c2, c3, hsp O a T π _ hy⟩
end OblivRAMLib2.Lift
end
section
set_option autoImplicit false
namespace OblivRAMLib2.ScanX
open OblivRAM OblivHT OblivHT2 OblivRAMLib OblivRAMLib2.ScanHT2 OblivRAMLib2.Lift
variable {w n K : ℕ}
theorem htCostX_mono {m₁ m₂ : ℕ} {M : Machine w K} {fuel : ℕ} {Cb Cl Ce Cb' Cl' Ce' : ℝ}
    {Sp Sp' : ℕ} (h : HTCostX n m₁ m₂ M fuel Cb Cl Ce Sp) (h1 : Cb ≤ Cb') (h2 : Cl ≤ Cl')
    (h3 : Ce ≤ Ce') (h4 : Sp ≤ Sp') : HTCostX n m₁ m₂ M fuel Cb' Cl' Ce' Sp' := by
  intro O a T π x hx
  obtain ⟨c1, c2, c3, c4⟩ := h O a T π x hx
  exact ⟨c1.trans h1, fun p hp => (c2 p hp).trans h2, c3.trans h3, fun e he => by
    have := c4 e he; omega⟩
theorem htSecureX_mono {m₁ m₂ : ℕ} {M : Machine w K} {fuel : ℕ} {ε ε' : ℝ}
    (h : HTSecureX n m₁ m₂ M fuel ε) (hε : ε ≤ ε') : HTSecureX n m₁ m₂ M fuel ε' := by
  obtain ⟨Sim, κ, hκ, hS⟩ := h
  exact ⟨Sim, κ, hκ, fun a T ha => close_mono (hS a T ha) hε⟩
theorem scan_noQuery (r : Rg w) (x : Fin 3 → Word w) (nx : Word w → Rg w) :
    (scanHT w n).step r ≠ .query x nx := by
  unfold scanHT
  simp only
  split_ifs <;> simp
theorem elemTrace_lt (i : ℕ) (hi : i < n) : ∀ e ∈ elemTrace i, e.2 < 3 * n := by
  intro e he
  simp only [elemTrace, List.mem_cons, List.mem_nil_iff, or_false] at he
  rcases he with rfl | rfl | rfl | rfl <;> simp <;> omega
theorem scanTr_lt : ∀ e ∈ scanTr n, e.2 < 3 * n := by
  intro e he
  simp only [scanTr, List.mem_flatMap, List.mem_range] at he
  obtain ⟨i, hi, he⟩ := he
  exact elemTrace_lt i hi e he
theorem loadArr_high (hw : 1 ≤ w) (I : Fin n → Elem w) (base m : ℕ) (hb : 3 * n ≤ base) :
    readArrAt base m (loadArr I) = fun _ => none := by
  funext i
  have hz : Word.zero w ≠ Word.ofNat w 1 := by
    intro h
    have := congrArg Fin.val h
    simp only [Word.zero, Word.ofNat] at this
    rw [Nat.mod_eq_of_lt (Nat.one_lt_two_pow (by omega))] at this
    exact absurd this (by norm_num)
  simp only [readArrAt, decElem]
  have : loadArr I (base + 3 * i + 0) = Word.zero w := by
    simp only [loadArr]; rw [dif_neg (by omega)]
  rw [if_neg]
  simpa using fun h' => hz (this.symm.trans (by simpa using h'))
theorem scan_x (hw : 2 ≤ w) (hn : n < 2 ^ w) (m₁ m₂ : ℕ) :
    ∃ fuel, (∀ τ b : ℕ, QueriesWithin (scanHT w n) τ b 2) ∧
      HTCostX n m₁ m₂ (scanHT w n) fuel 0 (4 * n) 0 (3 * n) ∧
      HTSecureX n m₁ m₂ (scanHT w n) fuel 0 := by
  have hz : NoStash (n := n) m₁ m₂ (scanHT w n) (4 * n + 2) := by
    intro O I x hx
    rw [build_run hw hn, PMF.support_pure, Set.mem_singleton_iff, Option.some.injEq] at hx
    subst hx
    exact ⟨loadArr_high (by omega) I _ _ le_rfl, loadArr_high (by omega) I _ _ (by omega)⟩
  refine ⟨4 * n + 2, fun τ b r x nx h => absurd h (scan_noQuery r x nx), ?_, ?_⟩
  · apply costX_of_cost _ _ _ _ _ _ hz
    · intro O a T π x hx
      obtain ⟨r2, m2, L, hL, -, htr⟩ := lookups_gen hw hn O a (a.input ∘ π) T
        (Function.update (setIn (fun _ => Word.zero w) buildCmd) 2 (two w))
        (loadArr (a.input ∘ π)) [] (a.input ∘ π) (build_regInv hw hn) (loadArr_inv hw hn _)
        (fun i => Or.inr rfl)
      simp only [realWith, build_run hw hn, PMF.pure_bind, hL, extract_run hw hn, PMF.pure_map,
        PMF.support_pure, Set.mem_singleton_iff] at hx
      rw [Option.some.injEq] at hx
      subst hx
      refine ⟨by simp, fun p hp => ?_, by simp⟩
      simp only [List.nil_append] at hp
      rw [htr p hp, scanTr_length]; push_cast; rfl
    · intro O a T π x hx
      obtain ⟨r2, m2, L, hL, -, htr⟩ := lookups_gen hw hn O a (a.input ∘ π) T
        (Function.update (setIn (fun _ => Word.zero w) buildCmd) 2 (two w))
        (loadArr (a.input ∘ π)) [] (a.input ∘ π) (build_regInv hw hn) (loadArr_inv hw hn _)
        (fun i => Or.inr rfl)
      simp only [realWith, build_run hw hn, PMF.pure_bind, hL, extract_run hw hn, PMF.pure_map,
        PMF.support_pure, Set.mem_singleton_iff] at hx
      rw [Option.some.injEq] at hx
      subst hx
      intro e he
      simp only [List.nil_append, List.append_nil, List.mem_flatMap] at he
      obtain ⟨p, hp, he⟩ := he
      rw [htr p hp] at he
      exact scanTr_lt e he
  · apply secureX_of_secure _ _ _ hz
    exact (scan_ht w n hw hn).2
end OblivRAMLib2.ScanX
end
section
set_option autoImplicit false
namespace SmallX
open OblivRAM OblivHT OblivHT2 OblivRAMLib2.ScanX OblivRAMLib2.ScanHT2
theorem small_ht_x_small (w n s : ℕ) (hn : 1 ≤ n) (hnw : 32 * n ≤ 2 ^ w)
    (hsm : 4 * n ≤ 2 ^ 1090) :
    ∃ (M : ℕ → ℕ → Machine w 960) (fuel : ℕ), ∀ τ b : ℕ, τ < 2 ^ w → b + 2 ≤ 2 ^ w →
      QueriesWithin (M τ b) τ b 2 ∧
      HTCostX n (min (2 * (s + 1)) n) 0 (M τ b) fuel (2 ^ 1090 * n) (2 ^ 1090) (2 ^ 1090 * n)
        (2 ^ 1090 * n) ∧
      HTSecureX n (min (2 * (s + 1)) n) 0 (M τ b) fuel
        (4 * ((s + 1).factorial : ℝ) / (32 * (n : ℝ)) ^ (s + 1)) := by
  have hw2 : 2 ≤ w := by
    by_contra h
    have : 2 ^ w ≤ 2 ^ 1 := Nat.pow_le_pow_right (by norm_num) (by omega)
    omega
  have hnl : n < 2 ^ w := by omega
  obtain ⟨fuel, hq, hc, hs⟩ := scan_x hw2 hnl (min (2 * (s + 1)) n) 0
  refine ⟨fun _ _ => scanHT w n, fuel, fun τ b _ _ => ⟨hq τ b, ?_, ?_⟩⟩
  · have hB : (0 : ℝ) ≤ 2 ^ 1090 * n :=
      mul_nonneg (pow_nonneg (by norm_num) _) (Nat.cast_nonneg _)
    refine htCostX_mono hc hB ?_ hB ?_
    · exact_mod_cast hsm
    · have h3 : 3 ≤ 2 ^ 1090 := le_trans (by norm_num : 3 ≤ 2 ^ 2)
        (Nat.pow_le_pow_right (by norm_num) (by norm_num))
      exact Nat.mul_le_mul_right n h3
  · refine htSecureX_mono hs (div_nonneg (mul_nonneg (by norm_num) (Nat.cast_nonneg _))
      (pow_nonneg (mul_nonneg (by norm_num) (Nat.cast_nonneg _)) _))
end SmallX
end
section
set_option autoImplicit false
namespace SmallX.CB
open OblivRAM OblivRAMLib PerfORAM SmallX.EmbedR960 OblivRAMLib2 OblivHT OblivHT2
open OblivRAMLib2.Retag
open OblivCircuit (Circuit)
variable {w : ℕ}
theorem c2_bound (β K : ℕ) : C2 β K (K + 1) ≤ 86 * (2 ^ (K + 1 - β) * (K + 2) ^ 3) := by
  unfold C2 PGCost.uU
  rw [show K + 1 + 1 = K + 2 by omega]
  set U := 2 ^ (K + 1 - β)
  set V := K + 2
  have a1 : (K + 1) ^ 3 ≤ V ^ 3 := Nat.pow_le_pow_left (by omega) 3
  have a2 : 1 ≤ V ^ 3 := Nat.one_le_pow _ _ (by omega)
  have a3 : (K + 1) * V ^ 2 ≤ V ^ 3 := by
    rw [pow_succ V 2, Nat.mul_comm (V ^ 2) V]; exact Nat.mul_le_mul_right _ (by omega)
  have a4 : V ^ 2 ≤ V ^ 3 := Nat.pow_le_pow_right (by omega) (by norm_num)
  have b1 : 2 * U * (K + 1) ^ 3 ≤ 2 * (U * V ^ 3) := by
    rw [Nat.mul_assoc]; exact Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ a1)
  have b2 : U ≤ U * V ^ 3 := Nat.le_mul_of_pos_right _ a2
  have b3 : 21 * (K + 1) * (U * V ^ 2) ≤ 21 * (U * V ^ 3) := by
    have : 21 * (K + 1) * (U * V ^ 2) = 21 * (U * ((K + 1) * V ^ 2)) := by ring
    rw [this]; exact Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ a3)
  have b4 : 62 * (U * V ^ 2) ≤ 62 * (U * V ^ 3) :=
    Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ a4)
  omega
theorem c_large (n : ℕ) (hbig : ¬ 4 * n ≤ 2 ^ 1090) : 1089 ≤ Nat.clog 2 n ∧ 1 < n := by
  have hnc : n ≤ 2 ^ Nat.clog 2 n := Nat.le_pow_clog (by norm_num) n
  have e1090 : (2 : ℕ) ^ 1090 = 4 * 2 ^ 1088 := by
    rw [show (1090 : ℕ) = 2 + 1088 from rfl, pow_add]; norm_num
  have h8 : (8 : ℕ) ≤ 2 ^ 1088 := le_trans (by norm_num : 8 ≤ 2 ^ 3)
    (Nat.pow_le_pow_right (by norm_num) (by norm_num))
  refine ⟨?_, by omega⟩
  by_contra h
  have : 2 ^ Nat.clog 2 n ≤ 2 ^ 1088 := Nat.pow_le_pow_right (by norm_num) (by omega)
  omega
theorem cI_le (hdist : OptShuffleAux.DistStmt) (n K G : ℕ) (hG : 2 ^ 1002 ≤ G) (hnK : n ≤ 2 ^ K)
    (hNw : n + (2 ^ K - n) < 2 ^ w) : Circuit.cost (BM.c0I hdist w n K) ≤ G * 3 * 2 ^ K := by
  have h := (BM.c0I_spec hdist n K hNw).2.2.1
  rw [show n + (2 ^ K - n) = 2 ^ K by omega] at h
  exact le_trans h (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ hG))
theorem cR_le (hdist : OptShuffleAux.DistStmt) (m₁ K G : ℕ) (hG : 2 ^ 1002 ≤ G) (hm : m₁ ≤ 2 ^ K)
    (hmw : m₁ < 2 ^ w) : Circuit.cost (BM.c0R hdist w m₁) ≤ G * 3 * 2 ^ K := by
  have h := (BM.c0R_spec hdist m₁ hmw).2.2.1
  exact le_trans h (Nat.mul_le_mul (Nat.mul_le_mul_right _ hG) hm)
theorem bE_le (L K G : ℕ) (hG : 2 ^ 1002 ≤ G) (hL : L ≤ 2 ^ K) : 2 ^ 1000 * 4 * L ≤ G * 3 * 2 ^ K := by
  have e : (2 : ℕ) ^ 1002 = 4 * 2 ^ 1000 := by rw [show (1002 : ℕ) = 2 + 1000 from rfl, pow_add]; norm_num
  calc 2 ^ 1000 * 4 * L ≤ 2 ^ 1000 * 4 * 2 ^ K := Nat.mul_le_mul_left _ hL
    _ ≤ 2 ^ 1002 * 3 * 2 ^ K := by rw [e]; exact Nat.mul_le_mul_right _ (by omega)
    _ ≤ G * 3 * 2 ^ K := Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ hG)
set_option maxHeartbeats 8000000 in
theorem large_core (hdist : OptShuffleAux.DistStmt) (w n s G : ℕ)
    (hw : (Nat.clog 2 n + 1) ^ 4 ≤ w) (hnw : 32 * n ≤ 2 ^ w)
    (hc1089 : 1089 ≤ Nat.clog 2 n) (hn1 : 1 < n) (hG : 2 ^ 1002 ≤ G) (hGw : 2 ^ 88 * G < 2 ^ w) :
    ∃ (M : ℕ → ℕ → Machine w 960) (fuel : ℕ), ∀ τ b : ℕ, τ < 2 ^ w → b + 2 ≤ 2 ^ w →
      QueriesWithin (M τ b) τ b 2 ∧
      HTCostX n (min (2 * (s + 1)) n) 0 (M τ b) fuel ((2 ^ 88 * (G * n) : ℕ) : ℝ) ((24 : ℕ) : ℝ)
        ((2 ^ 88 * (G * n) : ℕ) : ℝ) (2 ^ 88 * (G * n)) ∧
      HTSecureX n (min (2 * (s + 1)) n) 0 (M τ b) fuel
        (4 * ((s + 1).factorial : ℝ) / (32 * (n : ℝ)) ^ (s + 1)) := by
  obtain ⟨c, hc⟩ : ∃ c, c = Nat.clog 2 n := ⟨_, rfl⟩
  rw [← hc] at hw hc1089
  have hQn : 2 ^ (c - 1) < n := by
    have := Nat.pow_pred_clog_lt_self (b := 2) (by norm_num) hn1
    rwa [Nat.pred_eq_sub_one, ← hc] at this
  obtain ⟨N2, hN2⟩ : ∃ N2, N2 = 2 ^ (c - 1) := ⟨_, rfl⟩
  rw [← hN2] at hQn
  have pw : ∀ k, 2 ^ (c + k) = 2 ^ (k + 1) * N2 := fun k => by
    rw [hN2, ← pow_add]; congr 1; omega
  have e4 := pw 4; have e7 := pw 7; have e8 := pw 8; have e9 := pw 9
  norm_num at e4 e7 e8 e9
  have e0 : 2 ^ c = 2 * N2 := by have := pw 0; simpa using this
  have hnc : n ≤ 2 * N2 := by rw [← e0, hc]; exact Nat.le_pow_clog (by norm_num) n
  have hX2 : (c + 1) * 1090 ≤ (c + 1) ^ 2 := by rw [sq]; exact Nat.mul_le_mul_left _ (by omega)
  have hX4 : (c + 1) ^ 2 * 1090 ≤ (c + 1) ^ 4 := by
    rw [show (c + 1) ^ 4 = (c + 1) ^ 2 * (c + 1) ^ 2 by ring]
    exact Nat.mul_le_mul_left _ (by omega)
  have hwc : 2000 * (c + 1) ≤ w := by omega
  have hw5 : 5 ≤ w := by omega
  have hw4 : 4 ≤ w := by omega
  have hw2 : 2 ≤ w := by omega
  have hw1 : 1 ≤ w := by omega
  have hw3 : 3 ≤ w := by omega
  have hnw' : n < 2 ^ w := by omega
  obtain ⟨β, hβ⟩ : ∃ β, β = βOf w (c + 7) (c + 9) := ⟨_, rfl⟩
  obtain ⟨m₁, hm₁⟩ : ∃ m₁, m₁ = min (2 * (s + 1)) n := ⟨_, rfl⟩
  obtain ⟨BW, hBW⟩ : ∃ BW, BW = G * 3 * 2 ^ (c + 7) := ⟨_, rfl⟩
  have hm₁n : m₁ ≤ n := by rw [hm₁]; exact min_le_right _ _
  have hβ1 : 1 ≤ β := by rw [hβ]; exact βOf_pos w _ _ (by omega) (by omega)
  have hβK : β ≤ c + 7 + 1 := by rw [hβ]; exact βOf_le w _ _
  have hbw : (c + 9) * 8 * 2 ^ β ≤ w := by rw [hβ]; exact βOf_bw w _ _ (by omega) (by omega)
  obtain ⟨P, hP⟩ : ∃ P : BM.BP w, P = BM.mkBP hdist n m₁ (c + 8) (c + 7) (c + 4) (c + 9) β BW :=
    ⟨_, rfl⟩
  have hPK : P.K = c + 7 := by rw [hP]; rfl
  have hPj : P.j = c + 4 := by rw [hP]; rfl
  have hPz : P.z = c + 9 := by rw [hP]; rfl
  have hPβ : P.β = β := by rw [hP]; rfl
  have hL : BM.BLay P n m₁ := by
    rw [hP]; exact BM.mkBP_lay hdist n m₁ _ _ _ _ β BW (by rw [e4, e7]; omega) (by rw [e7]; omega)
  have hc1 : P.c1 = BM.c1C hdist n P.K P.Zb (BM.qwOf P) BW := by rw [hP]; rfl
  have hc2 : P.c2 = BM.c2C P.z P.β P.K (P.Hb - 1) P.Hb (c + 8) (3 * 2 ^ P.j) := by rw [hP]; rfl
  have hc3 : P.c3 = BM.c3C hdist m₁ P.SB (BM.qwOf P) BW := by rw [hP]; rfl
  obtain ⟨hS0, hSB, hT0, hZb, hHb, hjK, hnK⟩ := hL
  have hqw : BM.qwOf P = P.Hb + 2 ^ (P.K + 1) := rfl
  have e2K : 2 ^ P.K = 256 * N2 := by rw [hPK, e7]
  have e2K1 : 2 ^ (P.K + 1) = 512 * N2 := by rw [hPK, show c + 7 + 1 = c + 8 by omega, e8]
  have e2j : 2 ^ P.j = 32 * N2 := by rw [hPj, e4]
  have e2z : 2 ^ P.z = 1024 * N2 := by rw [hPz, e9]
  have hN1 : 1 ≤ N2 := by rw [hN2]; exact Nat.one_le_two_pow
  have hG1 : 1 ≤ G := le_trans Nat.one_le_two_pow hG
  obtain ⟨A, hA⟩ : ∃ A, A = G * N2 := ⟨_, rfl⟩
  have hA1 : 1 ≤ A := by rw [hA]; exact Nat.one_le_iff_ne_zero.2 (by positivity)
  have hBWA : BW = 768 * A := by rw [hBW, e7, hA]; ring
  have hAn : A ≤ G * n := by rw [hA]; exact Nat.mul_le_mul_left _ hQn.le
  have hGn : n ≤ G * n := Nat.le_mul_of_pos_left _ hG1
  obtain ⟨T, hT⟩ : ∃ T, T = 2 ^ 88 * (G * n) := ⟨_, rfl⟩
  have hTb : 2 ^ 80 * (G * n) ≤ T := by rw [hT]; exact Nat.mul_le_mul_right _ (by norm_num)
  have hTw : T < 2 ^ w * 2 ^ w := by
    rw [hT, ← Nat.mul_assoc]; exact Nat.mul_lt_mul'' hGw (by omega)
  have hQWv : BM.qwOf P = 3 * n + 2144 * N2 + 13 := by
    rw [hqw, hHb, hZb, hT0, hSB, hS0, e2K, e2K1, e2j]; omega
  have hSpT : BM.qwOf P + BW ≤ T := by rw [hQWv, hBWA]; omega
  have hNw : n + (2 ^ P.K - n) < 2 ^ w := by
    have : 2 ^ P.K < 2 ^ w := Nat.pow_lt_pow_right (by norm_num) (by rw [hPK]; omega)
    omega
  have hm₁w : m₁ < 2 ^ w := by omega
  have hB1 : Circuit.cost (BM.c0I hdist w n P.K) ≤ BW := by
    rw [hBW, ← hPK]; exact cI_le hdist n P.K G hG (by rw [e2K]; omega) hNw
  have hB3 : Circuit.cost (BM.c0R hdist w m₁) ≤ BW := by
    rw [hBW, ← hPK]; exact cR_le hdist m₁ P.K G hG (by rw [e2K]; omega) hm₁w
  have R1 := res8_c1 hdist n P.K P.Zb (BM.qwOf P) BW (by rw [hZb, hT0, hSB]; omega)
    (by rw [hZb]; omega) (by rw [hQWv, hZb, hT0, hSB, hS0, e2K, e2j]; omega) hB1 hNw
  have hKs : P.K * 2 ^ (P.β - 1) ≤ w := by
    rw [hPβ, hPK]
    have : 2 ^ (β - 1) ≤ 2 ^ β := Nat.pow_le_pow_right (by norm_num) (by omega)
    have h1 : (c + 7) * 2 ^ (β - 1) ≤ (c + 9) * 8 * 2 ^ β := Nat.mul_le_mul (by omega) this
    omega
  have R2 := res8_c2 (w := w) P.z P.β P.K P.Hb (c + 8) (3 * 2 ^ P.j) (by rw [hHb]; omega)
    (by rw [hPβ]; exact hβ1) (by rw [hPβ, hPK]; exact hβK) hKs
  have R3 := res8_c3 hdist m₁ P.SB (BM.qwOf P) BW (by rw [hQWv, hSB]; omega) hB3 hm₁w
  have hLw2 : 3 * 2 ^ P.j < 2 ^ w := by rw [e2j]; omega
  have RA := res8_cE1 (w := w) (3 * 2 ^ P.j) P.T0 (BM.qwOf P) (BM.qwOf P + BW)
    (by rw [hQWv, hT0, hSB, e2K, hS0, e2j]; omega) (by rw [hBWA]; omega)
  have RB := res8_cE2 hdist n (3 * 2 ^ P.j) P.T0 (BM.qwOf P) BW hLw2 (by rw [e2j]; omega)
    (by rw [hT0, hSB]; omega) (by rw [hQWv, hT0, hSB, e2K, hS0, e2j]; omega)
    (by rw [hBW, ← hPK]; exact bE_le _ _ G hG (by rw [e2j, e2K]; omega))
  have hC2v : C2 P.β P.K (c + 8) ≤ 2 ^ 37 * n := by
    have h1 := c2_bound P.β P.K
    have h2 := unit_bound n c w hc1089 (by rw [← hN2]; exact hQn) hw
    rw [hPβ, hPK] at h1 ⊢
    rw [← hβ] at h2
    rw [show c + 8 = c + 7 + 1 by omega]
    have h3 : 86 * (2 ^ (c + 7 + 1 - β) * (c + 7 + 2) ^ 3) ≤ 86 * (2 ^ 30 * n) :=
      Nat.mul_le_mul_left _ h2
    omega
  have hC1 : BM.CircOK P.c1 := by
    rw [hc1]; exact circOK_of R1 (by rw [hBWA]; omega) hw5
  have hC2 : BM.CircOK P.c2 := by rw [hc2]; exact circOK_of R2 (by omega) hw5
  have hC3 : BM.CircOK P.c3 := by rw [hc3]; exact circOK_of R3 (by rw [hBWA]; omega) hw5
  have hCE1 : BM.CircOK (EX.cE1 (w := w) (3 * 2 ^ P.j) P.T0 (BM.qwOf P)) :=
    circOK_of RA (by rw [e2j]; omega) hw5
  have hCE2 : BM.CircOK (EX.cE2 (w := w) hdist n (3 * 2 ^ P.j) P.T0 (BM.qwOf P) BW) :=
    circOK_of RB (by rw [e2j, hBWA]; omega) hw5
  obtain ⟨f0, hf0⟩ : ∃ f0, f0 = EX.FX (EX.cE1 (w := w) (3 * 2 ^ P.j) P.T0 (BM.qwOf P))
      (EX.cE2 (w := w) hdist n (3 * 2 ^ P.j) P.T0 (BM.qwOf P) BW) n 0 + 30 := ⟨_, rfl⟩
  have hfuel0 : f0 ≤ BM.bF P f0 := by unfold BM.bF; omega
  have hKw : P.K < w := by rw [hPK]; omega
  have instNE : Nonempty (Fin n ↪ Fin (2 ^ P.K)) := ⟨Fin.castLEEmb (by rw [e2K]; omega)⟩
  have hspec := EX.specB_MX (instNeEmbEX6 := instNE) hdist P n s (c + 8) BW f0
    ⟨hS0, hSB, hT0, hZb, hHb, by rw [← hm₁]; exact hjK, hnK⟩ hw4 hKw
    (by rw [hPβ]; exact hβ1) (by rw [hPβ, hPK]; exact hβK) (by rw [hPβ, hPz]; exact hbw)
    (by rw [e2K1, e2z]; omega) (by rw [e2z]; omega) (by rw [hPj, hPz]; omega)
    (by rw [e2K, e8]; omega) (by rw [e2j]; omega) hnw'
    (by rw [hPj]; omega) (by rw [hPj]; omega) hc1 hc2
    (by rw [← hm₁]; exact hc3) hB1 (by rw [← hm₁]; exact hB3) hC1 hC2
    hC3 (by rw [← hm₁]; exact hm₁w)
    (by rw [hBW, ← hPK]; exact bE_le _ _ G hG (by rw [e2j, e2K]; omega)) hCE1 hCE2 (by omega)
  have hcost : HTCostX n m₁ 0 (EX.MXP hdist P n BW) (BM.bF P f0) ((T : ℕ) : ℝ) ((24 : ℕ) : ℝ)
      ((T : ℕ) : ℝ) T := by
    refine CostG.htcostX_gen _ _ T 24 T T CkxMach.RegOK ?_ ?_ ?_
    · intro O J y hy
      rw [BM.setIn_build] at hy
      have hz : ∀ m1 ∈ (RunD P.c1 (loadArr J)).support, ∀ x, P.Hb ≤ x →
          (x - P.Hb) * 2 ^ (P.β - 1) < 2 ^ P.K → m1 x = Word.zero w := by
        intro m1 hm1 x hx1 _
        rw [hc1, BM.c1_law hdist P.K P.Zb (BM.qwOf P) BW J (by rw [hZb, hT0, hSB]; omega)
          (by rw [hZb]; omega) (by rw [hQWv, hZb, hT0, hSB, hS0, e2K, e2j]; omega) hB1,
          PMF.support_map] at hm1
        obtain ⟨t1, -, rfl⟩ := hm1
        exact BM.m1_low hdist P m₁ ⟨hS0, hSB, hT0, hZb, hHb, hjK, hnK⟩ J t1 x
          (by rw [hHb, hZb, hT0, hSB] at hx1; omega)
          (Or.inr (by rw [hHb] at hx1; omega))
      have hbw' : 2 * (P.z * 8) * 2 ^ (P.β - 1) ≤ w := by
        have : 2 * 2 ^ (P.β - 1) = 2 ^ P.β := by rw [← pow_succ']; congr 1; rw [hPβ]; omega
        calc 2 * (P.z * 8) * 2 ^ (P.β - 1) = P.z * 8 * (2 * 2 ^ (P.β - 1)) := by ring
          _ = P.z * 8 * 2 ^ P.β := by rw [this]
          _ ≤ w := by rw [hPz, hPβ]; exact hbw
      obtain ⟨r, m', tb, rfl, hr, hlen, haddr⟩ := build_cost P
        (EX.exB (CkxLook.lay P.j P.T0 (2 ^ P.j / 2) 0) n (BM.qwOf P) (P.T0 + 4 * (3 * 2 ^ P.j))
          (EX.cE1 (w := w) (3 * 2 ^ P.j) P.T0 (BM.qwOf P))
          (EX.cE2 (w := w) hdist n (3 * 2 ^ P.j) P.T0 (BM.qwOf P) BW)) O (loadArr J) hw3
        (Nat.pow_lt_pow_right (by norm_num) hKw) hbw' (by rw [hHb]; omega) (by rw [hPj]; omega)
        (by rw [hPz]; omega) (by rw [hPβ]; exact hβ1) (by rw [hZb]; omega) hC1 hC2 hC3 hz f0 T
        (by rw [hc1]; exact addr_mono R1.2.2.2.2 (by omega))
        (by rw [hc2]; exact addr_mono R2.2.2.2.2 (by rw [hqw] at hSpT; omega))
        (by rw [hc3]; exact addr_mono R3.2.2.2.2 (by omega))
        (by rw [hqw] at hSpT; omega) (by rw [hSB, e2z]; rw [hQWv] at hSpT; omega) y hy
      refine ⟨r, m', tb, rfl, hr, ?_, haddr⟩
      have k1 := R1.2.2.1; have k2 := R2.2.2.1; have k3 := R3.2.2.1
      rw [← hc1] at k1; rw [← hc2] at k2; rw [← hc3] at k3
      rw [hBWA] at k1 k3
      rw [e2K] at hlen
      omega
    · intro O r mem x hx hr y hy
      obtain ⟨r', m', t, h1, h2, h3, h4⟩ := lookup_costMX P n (BM.qwOf P) (P.T0 + 4 * (3 * 2 ^ P.j))
        (EX.cE1 (w := w) (3 * 2 ^ P.j) P.T0 (BM.qwOf P))
        (EX.cE2 (w := w) hdist n (3 * 2 ^ P.j) P.T0 (BM.qwOf P) BW) hw5
        (by rw [hPj]; omega) (by rw [hPj]; omega) _ (by omega) O r mem x hx hr y hy
      refine ⟨r', m', t, h1, h2, h3, fun e he => ?_⟩
      have := h4 e he
      have hd : 2 ^ P.j / 2 = 16 * N2 := by rw [e2j]; omega
      rw [hd, hT0, hSB, e2K, hS0, e2j] at this
      omega
    · intro O r mem hr y hy
      obtain ⟨r', m', te, rfl, rfl⟩ := EX.extract_supp P (CkxLook.lay P.j P.T0 (2 ^ P.j / 2) 0) n
        (BM.qwOf P) (P.T0 + 4 * (3 * 2 ^ P.j)) _ _ hw4 hnw' hCE1 hCE2 (CkShrink.det_accC _ _ _ _)
        (EX.cE2_det hdist n _ _ _ _ hLw2) O r mem _ (by omega) y hy
      refine ⟨r', m', _, rfl, ?_, ?_⟩
      · rw [EX.teX_length, circTrace_length, circTrace_length]
        have k1 := RA.2.2.1; have k2 := RB.2.2.1
        have q1 : 3 * 2 ^ P.j = 96 * N2 := by rw [e2j]; ring
        omega
      · intro e he
        have := EX.teX_addr _ _ n (BM.qwOf P) (P.T0 + 4 * (3 * 2 ^ P.j)) (BM.qwOf P + BW)
          (trace_addr _ RA.2.2.2.2) (trace_addr _ RB.2.2.2.2) (by rw [hBWA]; omega)
          (by rw [hQWv, hT0, hSB, e2K, hS0, e2j]; omega) e he
        omega
  rw [← hT]
  subst hm₁
  refine ⟨fun τ b => retag (tagF τ b) (EX.MXP hdist P n BW), BM.bF P f0, fun τ b hτ hb' =>
    ⟨queriesWithin_retag τ b hτ hb' _, htCostX_retag _ _ _ _ _ _ _ hcost, ?_⟩⟩
  have hS := specB_retag (tagF (w := w) τ b) _ hspec
  refine secureB_of_spec hw2 hS (hshT_uniform τ b hw1 (by rw [hPj]; omega) hb') _ (fun I hI => ?_)
  have := goodC_tag_prob hw1 (j := P.j) (s := s) (by rw [hPj]; omega) τ b hb' I
  simp only [Function.comp_def] at this ⊢
  rw [this]
  exact CuckooHT.goodC_bound hw1 (by rw [hPj]; omega) (by omega) (by rw [e2j]; omega) I hI
theorem small_ht_x_large (hdist : OptShuffleAux.DistStmt) (w n s : ℕ)
    (hw : (Nat.clog 2 n + 1) ^ 4 ≤ w) (hn : 1 ≤ n) (hnw : 32 * n ≤ 2 ^ w)
    (hbig : ¬ 4 * n ≤ 2 ^ 1090) :
    ∃ (M : ℕ → ℕ → Machine w 960) (fuel : ℕ), ∀ τ b : ℕ, τ < 2 ^ w → b + 2 ≤ 2 ^ w →
      QueriesWithin (M τ b) τ b 2 ∧
      HTCostX n (min (2 * (s + 1)) n) 0 (M τ b) fuel (2 ^ 1090 * n) (2 ^ 1090) (2 ^ 1090 * n)
        (2 ^ 1090 * n) ∧
      HTSecureX n (min (2 * (s + 1)) n) 0 (M τ b) fuel
        (4 * ((s + 1).factorial : ℝ) / (32 * (n : ℝ)) ^ (s + 1)) := by
  obtain ⟨hc, hn1⟩ := c_large n hbig
  have h1090 : 1090 < w := by
    have h2 : (Nat.clog 2 n + 1) ^ 2 ≤ (Nat.clog 2 n + 1) ^ 4 :=
      Nat.pow_le_pow_right (by omega) (by norm_num)
    have h3 : (Nat.clog 2 n + 1) * 2 ≤ (Nat.clog 2 n + 1) ^ 2 := by
      rw [sq]; exact Nat.mul_le_mul_left _ (by omega)
    omega
  have hGw : 2 ^ 88 * 2 ^ 1002 < 2 ^ w := by
    rw [← pow_add]; exact Nat.pow_lt_pow_right (by norm_num) h1090
  obtain ⟨M, fuel, h⟩ := large_core hdist w n s (2 ^ 1002) hw hnw hc hn1 le_rfl hGw
  have hT : ((2 ^ 88 * (2 ^ 1002 * n) : ℕ) : ℝ) = 2 ^ 1090 * (n : ℝ) := by
    rw [← Nat.mul_assoc, ← pow_add]; push_cast; ring
  refine ⟨M, fuel, fun τ b hτ hb => ?_⟩
  obtain ⟨h1, h2, h3⟩ := h τ b hτ hb
  refine ⟨h1, ScanX.htCostX_mono h2 (le_of_eq hT) ?_ (le_of_eq hT) (le_of_eq ?_), h3⟩
  · have : (24 : ℝ) ≤ 2 ^ 1090 := le_trans (by norm_num : (24 : ℝ) ≤ 2 ^ 5)
      (pow_le_pow_right₀ (by norm_num) (by norm_num))
    exact_mod_cast this
  · rw [← Nat.mul_assoc, ← pow_add]
theorem small_ht_x_main (hdist : OptShuffleAux.DistStmt) (w n s : ℕ)
    (hw : (Nat.clog 2 n + 1) ^ 4 ≤ w) (hn : 1 ≤ n) (hnw : 32 * n ≤ 2 ^ w) :
    ∃ (M : ℕ → ℕ → Machine w 960) (fuel : ℕ), ∀ τ b : ℕ, τ < 2 ^ w → b + 2 ≤ 2 ^ w →
      QueriesWithin (M τ b) τ b 2 ∧
      HTCostX n (min (2 * (s + 1)) n) 0 (M τ b) fuel (2 ^ 1090 * n) (2 ^ 1090) (2 ^ 1090 * n)
        (2 ^ 1090 * n) ∧
      HTSecureX n (min (2 * (s + 1)) n) 0 (M τ b) fuel
        (4 * ((s + 1).factorial : ℝ) / (32 * (n : ℝ)) ^ (s + 1)) := by
  by_cases h : 4 * n ≤ 2 ^ 1090
  · exact small_ht_x_small w n s hn hnw h
  · exact small_ht_x_large hdist w n s hw hn hnw h
end SmallX.CB
end
open OblivRAM OblivHT OblivHT2
theorem solution (w n s : ℕ) (hw : (Nat.clog 2 n + 1) ^ 4 ≤ w) (hn : 1 ≤ n)
    (hnw : 32 * n ≤ 2 ^ w) :
    ∃ (M : ℕ → ℕ → Machine w 960) (fuel : ℕ), ∀ τ b : ℕ, τ < 2 ^ w → b + 2 ≤ 2 ^ w →
      QueriesWithin (M τ b) τ b 2 ∧
      HTCostX n (min (2 * (s + 1)) n) 0 (M τ b) fuel (2 ^ 1090 * n) (2 ^ 1090) (2 ^ 1090 * n)
        (2 ^ 1090 * n) ∧
      HTSecureX n (min (2 * (s + 1)) n) 0 (M τ b) fuel
        (4 * ((s + 1).factorial : ℝ) / (32 * (n : ℝ)) ^ (s + 1)) :=
  SmallX.CB.small_ht_x_main (fun w s n hs mark hn => OptCompact.distribution w s n hs mark hn)
    w n s hw hn hnw
