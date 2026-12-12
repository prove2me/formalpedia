-- Prove2me | solution 1 for OptORAM.optorama_bridge
-- status  : ACCEPTED   (prove)
-- author  : @axhoover
-- created : 2026-12-12T18:35:19.447842+00:00
-- url     : https://prove2.me/submissions/34f63841-4be2-4d41-a405-aa0930676f63

import Mathlib
import Definitions.hex_76.hex_60.Def_OblivRAM
import Definitions.hex_fb.hex_11.Def_OblivHT2
import Definitions.hex_fb.hex_27.Def_OblivCircuit
import Definitions.hex_50.hex_15.Def_OptCompact
import Definitions.hex_23.hex_dd.Def_GirvingAKS_Seiferas
import Definitions.hex_42.hex_01.Def_OptShuffle
import Definitions.hex_6e.hex_7f.Def_OblivHT
import Definitions.hex_e5.hex_1f.Def_OptORAMMachine
import Definitions.hex_da.hex_49.Def_OptORAMWorld
import Definitions.hex_50.hex_85.Def_OptORAMBridge
import Theorems.hex_2b.hex_cd.Thm_OptORAM_optorama_step_noreb
import Theorems.hex_3e.hex_1e.Thm_OptORAM_optorama_step_reb
set_option autoImplicit false
set_option autoImplicit false
section
set_option autoImplicit false
namespace Headline.Dict
open OblivRAM
variable {w : ℕ}
theorem viewL_zero (m : Mem w) : ∀ n i, viewL m n i 0 = []
  | 0, _ => rfl
  | n + 1, i => by simp [viewL, viewL_zero m n (i + 1)]
theorem sortedL_zero (m : Mem w) : ∀ n i, SortedL m n i 0
  | 0, _ => trivial
  | n + 1, i => ⟨fun h => by simp at h, by simpa using sortedL_zero m n (i + 1)⟩
theorem rep_start (m : Mem w) (lv bB nB : ℕ) (hB : Sorted (arr m bB nB)) :
    Rep m lv 0 bB nB (arr m bB nB) :=
  ⟨⟨sortedL_zero m lv 0, hB⟩, fun k => by simp [dview, viewL_zero]⟩
end Headline.Dict
end
section
set_option autoImplicit false
set_option linter.dupNamespace false
namespace Headline.PRun
open OblivRAM OblivRAMLib OblivRAMLib.Machine CombX.Wrap CombX.Call Headline.Regmap Headline.Dict Headline.PExec Headline.PProc Headline.DOpP Headline.XLoop Headline.DOp Headline.GCall Headline.PForm Headline.CCall
variable {w : ℕ}
section mrun
open Headline.Access Headline.Rebuild
theorem cntQ_liftH (p : List (PIns (CS w) w)) : cntQ (p.map liftH) = cntQ p := by
  induction p with
  | nil => rfl
  | cons i p ih => cases i <;> simp [liftH, cntQ, ih]
end mrun
end Headline.PRun
end
section
set_option autoImplicit false
namespace Headline.WIdeal
open OblivRAM Headline.Dict Headline.PExec Headline.PProc
variable {w : ℕ}
section ievl
variable {σ : Type} (NP : ℕ) (hNP : 0 < NP)
theorem ievl_append (q : List (PIns σ w)) : ∀ (p : List (PIns σ w)) (s : σ) (D : Fin NP → Word w)
    (S : ℕ → Trace) (i : ℕ),
    (ievl NP hNP (p ++ q) s D S i).1 =
      (ievl NP hNP q (ievl NP hNP p s D S i).1 (ievl NP hNP p s D S i).2.1 S (i + cntQ p)).1 ∧
    (ievl NP hNP (p ++ q) s D S i).2.1 =
      (ievl NP hNP q (ievl NP hNP p s D S i).1 (ievl NP hNP p s D S i).2.1 S (i + cntQ p)).2.1 := by
  intro p
  induction p with
  | nil => intro s D S i; exact ⟨rfl, rfl⟩
  | cons ins p ih =>
    intro s D S i
    cases ins with
    | up u => exact ih _ D S i
    | acc a u =>
      simp only [List.cons_append, ievl, cntQ]
      rw [show i + (cntQ p + 1) = i + 1 + cntQ p by omega]
      exact ih _ _ S (i + 1)
end ievl
section multi
open Headline.PRun Headline.PForm
variable (NP : ℕ) (hNP : 0 < NP) {V : ℕ → Type} (ν : ∀ c, PMF (V c)) (prog : ∀ c, V c → List (PIns (CS w) w))
  {NL : ℕ} (A : Adversary w NL) (S : ℕ → Trace)
theorem ievl_progM (T c : ℕ) (v : VT V (T + 1) c) (x : MS w) (D : Fin NP → Word w) (i : ℕ) :
    (ievl NP hNP (progM prog A (T + 1) c v) x D S i).1 =
      (ievl NP hNP (progM prog A T (c + 1) v.2) (cacc NP hNP prog A S c v.1 (x, D, i)).1
        (cacc NP hNP prog A S c v.1 (x, D, i)).2.1 S (cacc NP hNP prog A S c v.1 (x, D, i)).2.2).1 := by
  simp only [progM, ievl]
  rw [(ievl_append NP hNP _ _ _ _ _ _).1]
  simp only [ievl, cacc, cntQ_liftH]
theorem cLaw_zero (c : ℕ) (x : CSt w NP) : cLaw NP hNP ν prog A S 0 c x = PMF.pure (kO x.1) := by
  simp only [cLaw, muT, progM, ievl]
  exact PMF.pure_map _ _
theorem cLaw_succ (T c : ℕ) (x : CSt w NP) :
    cLaw NP hNP ν prog A S (T + 1) c x =
      (ν c).bind fun a => cLaw NP hNP ν prog A S T (c + 1) (cacc NP hNP prog A S c a x) := by
  unfold cLaw
  simp only [muT, PMF.map_bind]
  congr 1; funext a
  rw [PMF.map_comp]
  congr 1; funext v
  exact congrArg kO (ievl_progM NP hNP prog A S T c (pairVT a v) x.1 x.2.1 x.2.2)
end multi
end Headline.WIdeal
end
section
set_option autoImplicit false
namespace Headline.WSys
open OblivRAM OblivHT OblivHT2 OblivRAMLib Headline.Lazy
noncomputable def oB {Ω β : Type} (f : Ω → PMF (Option β)) : Option Ω → PMF (Option β)
  | none => PMF.pure none
  | some s => f s
noncomputable def runS {Ω : Type} : List (Step Ω) → Ω → PMF (Option Ω)
  | [], s => PMF.pure (some s)
  | f :: l, s => (f s).bind (oB (runS l))
theorem runS_nil {Ω : Type} (s : Ω) : runS [] s = PMF.pure (some s) := rfl
theorem runS_cons {Ω : Type} (f : Step Ω) (l : List (Step Ω)) (s : Ω) :
    runS (f :: l) s = (f s).bind (oB (runS l)) := rfl
theorem oB_bind {Ω β γ : Type} (f : Ω → PMF (Option β)) (g : β → PMF (Option γ)) (o : Option Ω) :
    (oB f o).bind (oB g) = oB (fun s => (f s).bind (oB g)) o := by
  rcases o with _ | s
  · simp only [oB, PMF.pure_bind]
  · rfl
theorem runS_append {Ω : Type} (l₁ l₂ : List (Step Ω)) (s : Ω) :
    runS (l₁ ++ l₂) s = (runS l₁ s).bind (oB (runS l₂)) := by
  induction l₁ generalizing s with
  | nil => simp only [List.nil_append, runS_nil, PMF.pure_bind, oB]
  | cons f l ih =>
    simp only [List.cons_append, runS_cons, PMF.bind_bind]
    congr 1; funext o
    rw [oB_bind]
    rcases o with _ | s'
    · rfl
    · exact ih s'
theorem split {Ω : Type} (pre life post : List (Step Ω)) (s : Ω) :
    runS (pre ++ life ++ post) s =
      (runS pre s).bind (oB fun p => (runS life p).bind (oB (runS post))) := by
  rw [runS_append, runS_append, PMF.bind_bind]
  congr 1; funext o
  rw [oB_bind]
end Headline.WSys
end
section
set_option autoImplicit false
namespace Headline.WOram
open OblivRAM OblivHT OblivHT2 OblivRAMLib Headline.Lazy Headline.WSys
variable {w K m₁ m₂ : ℕ}
section steps
variable (P : WPar w K m₁ m₂) (k : ℕ) (O : Oracle w)
theorem runF_append (l₁ l₂ : List (Ev P.Lab)) (ω : P.St) :
    runF P k O (l₁ ++ l₂) ω = (runF P k O l₁ ω).bind (runF P k O l₂) := by
  induction l₁ generalizing ω with
  | nil => simp only [List.nil_append, runF, PMF.pure_bind]
  | cons e l ih =>
    simp only [List.cons_append, runF, PMF.bind_bind]
    congr 1; funext ω'; exact ih ω'
end steps
section dead
variable (P : WPar w K m₁ m₂) (k : ℕ) (O : Oracle w)
theorem supp_some {α β : Type} {μ : PMF α} {f : α → Option β} {b : β}
    (h : some b ∈ (μ.map f).support) : ∃ a, f a = some b := by
  rw [PMF.support_map] at h; obtain ⟨a, -, ha⟩ := h; exact ⟨a, ha⟩
theorem stepN_dead (e : Ev P.Lab) (ω : P.St) :
    ∀ ω', some ω' ∈ (stepN P k O e ω).support → ω'.dead = ω.dead := by
  intro ω' h
  cases e with
  | env l => obtain ⟨u, hu⟩ := supp_some h; cases hu; rfl
  | mrg i => obtain ⟨u, hu⟩ := supp_some h; cases hu; rfl
  | bld i =>
    simp only [stepN, bldS] at h
    split_ifs at h
    · obtain ⟨u, hu⟩ := supp_some h; cases hu; rfl
    · obtain ⟨o, ho⟩ := supp_some h
      rcases o with _ | ⟨r1, mem1, tb⟩
      · cases ho
      · cases ho; rfl
  | lk i =>
    simp only [stepN, lkS] at h
    split_ifs at h
    · split at h <;> (rw [PMF.support_pure, Set.mem_singleton_iff] at h; cases h; rfl)
    · split at h
      · obtain ⟨o, ho⟩ := supp_some h
        rcases o with _ | ⟨r', mem', tr⟩
        · cases ho
        · cases ho; rfl
      · rw [PMF.support_pure, Set.mem_singleton_iff] at h; cases h; rfl
  | ext i =>
    simp only [stepN, extS] at h
    split_ifs at h
    · split at h
      · simp only [extI, PMF.mem_support_bind_iff] at h
        obtain ⟨f, -, σ₁, -, σ₂, -, h⟩ := h
        obtain ⟨σ, hσ⟩ := supp_some h; cases hσ; rfl
      · rw [PMF.support_pure, Set.mem_singleton_iff] at h; cases h; rfl
    · split at h
      · obtain ⟨o, ho⟩ := supp_some h
        rcases o with _ | ⟨_, mem3, te⟩
        · cases ho
        · cases ho; rfl
      · rw [PMF.support_pure, Set.mem_singleton_iff] at h; cases h; rfl
theorem stepF_dead (e : Ev P.Lab) (ω : P.St) (hd : ω.dead = true) :
    ∀ ω' ∈ (stepF P k O e ω).support, ω'.dead = true := by
  intro ω' h
  rw [stepF, PMF.support_map] at h
  obtain ⟨o, ho, rfl⟩ := h
  rcases o with _ | ω''
  · rfl
  · show ω''.dead = true
    rw [stepN_dead P k O e ω ω'' ho, hd]
theorem runF_dead (l : List (Ev P.Lab)) (ω : P.St) (hd : ω.dead = true) :
    ∀ ω' ∈ (runF P k O l ω).support, ω'.dead = true := by
  induction l generalizing ω with
  | nil => intro ω' h; rw [runF, PMF.support_pure, Set.mem_singleton_iff] at h; subst h; exact hd
  | cons e l ih =>
    intro ω' h
    rw [runF, PMF.mem_support_bind_iff] at h
    obtain ⟨ω'', h1, h2⟩ := h
    exact ih ω'' (stepF_dead P k O e ω hd ω'' h1) ω' h2
end dead
end Headline.WOram
end
section
set_option autoImplicit false
namespace Headline.WSim
open OblivRAM Headline.WOram Headline.WIdeal Headline.PRun Headline.PForm Headline.PProc
variable {w K m₁ m₂ : ℕ}
section flag
variable (P : WPar w K m₁ m₂) (k : ℕ) (O : Oracle w)
theorem stepN_flag (e : Ev P.Lab) (ω : P.St) (hf : ω.flag = true) :
    ∀ o ∈ (stepN P k O e ω).support, ∀ ω', o = some ω' → ω'.flag = true := by
  intro o ho ω' hω'
  subst hω'
  cases e with
  | env l =>
    simp only [stepN, PMF.support_map, Set.mem_image] at ho
    obtain ⟨u, -, hu⟩ := ho
    cases hu; exact hf
  | mrg i =>
    simp only [stepN, PMF.support_map, Set.mem_image] at ho
    obtain ⟨u, -, hu⟩ := ho
    cases hu; simp [setInp, hf]
  | bld i =>
    simp only [stepN, bldS] at ho
    split_ifs at ho
    · simp only [PMF.support_map, Set.mem_image] at ho
      obtain ⟨L, -, hL⟩ := ho
      cases hL; exact hf
    · simp only [PMF.support_map, Set.mem_image] at ho
      obtain ⟨z, -, hz⟩ := ho
      rcases z with _ | ⟨r1, mem1, tb⟩
      · cases hz
      · cases hz; exact hf
  | lk i =>
    simp only [stepN, lkS] at ho
    split_ifs at ho
    · split at ho
      · simp only [PMF.support_pure, Set.mem_singleton_iff] at ho
        cases ho; exact hf
      · simp only [PMF.support_pure, Set.mem_singleton_iff] at ho
        cases ho; exact hf
    · split at ho
      · simp only [PMF.support_map, Set.mem_image] at ho
        obtain ⟨z, -, hz⟩ := ho
        rcases z with _ | ⟨r', mem', tr⟩
        · cases hz
        · cases hz; exact hf
      · simp only [PMF.support_pure, Set.mem_singleton_iff] at ho
        cases ho; exact hf
  | ext i =>
    simp only [stepN, extS] at ho
    split_ifs at ho
    · split at ho
      · simp only [extI, PMF.mem_support_bind_iff, PMF.support_map, Set.mem_image] at ho
        obtain ⟨_, -, _, -, _, -, _, -, hz⟩ := ho
        cases hz; simp [finW, hf]
      · simp only [PMF.support_pure, Set.mem_singleton_iff] at ho
        cases ho; exact hf
    · split at ho
      · simp only [PMF.support_map, Set.mem_image] at ho
        obtain ⟨z, -, hz⟩ := ho
        rcases z with _ | ⟨_, mem3, te⟩
        · cases hz
        · cases hz; simp [finW, hf]
      · simp only [PMF.support_pure, Set.mem_singleton_iff] at ho
        cases ho; exact hf
theorem stepF_flag (e : Ev P.Lab) (ω : P.St) (hf : ω.flag = true) :
    ∀ ω' ∈ (stepF P k O e ω).support, ω'.flag = true := by
  intro ω' h
  rw [stepF, PMF.support_map] at h
  obtain ⟨o, ho, rfl⟩ := h
  rcases o with _ | ω''
  · exact hf
  · exact stepN_flag P k O e ω hf _ ho ω'' rfl
theorem runF_flag (l : List (Ev P.Lab)) (ω : P.St) (hf : ω.flag = true) :
    ∀ ω' ∈ (runF P k O l ω).support, ω'.flag = true := by
  induction l generalizing ω with
  | nil => intro ω' h; rw [runF, PMF.support_pure, Set.mem_singleton_iff] at h; subst h; exact hf
  | cons e l ih =>
    intro ω' h
    rw [runF, PMF.mem_support_bind_iff] at h
    obtain ⟨ω1, h1, h2⟩ := h
    exact ih ω1 (stepF_flag P k O e ω hf ω1 h1) ω' h2
theorem out_bad {β : Type} (F : P.R → β) (l : List (Ev P.Lab)) (ω : P.St) (hb : Bad P ω) (h : β) :
    ((runF P k O l ω).bind (outW P F)) (some (h, false)) = 0 := by
  rw [PMF.bind_apply]
  refine ENNReal.tsum_eq_zero.2 fun ω' => ?_
  by_cases h' : ω' ∈ (runF P k O l ω).support
  · have hb' : Bad P ω' := by
      rcases hb with hd | hf
      · exact Or.inl (runF_dead P k O l ω hd ω' h')
      · exact Or.inr (runF_flag P k O l ω hf ω' h')
    rw [outW, PMF.pure_apply]
    rcases hb' with hd | hf
    · simp [hd]
    · by_cases hd : ω'.dead = true
      · simp [hd]
      · simp [hd, hf]
  · rw [PMF.apply_eq_zero_iff _ _ |>.2 h', zero_mul]
end flag
section sim
variable (P : WPar w K m₁ m₂) (O : Oracle w) (NP : ℕ) (hNP : 0 < NP) {V : ℕ → Type}
  (ν : ∀ c, PMF (V c)) (prog : ∀ c, V c → List (PIns (CS w) w)) {NL : ℕ} (A : Adversary w NL)
  (S : ℕ → Trace) (accW : ℕ → List (Ev P.Lab)) (Rel : ℕ → P.St → CSt w NP → Prop)
theorem sim_aux (F : P.R → Hist w) (T : ℕ) (hst : ∀ c < T, StepRel P O NP hNP ν prog A S accW Rel c)
    (hfin : ∀ ω x, Rel T ω x → ¬ Bad P ω → kO x.1 = some (F ω.r)) (h : Hist w) :
    ∀ j c, c + j = T → ∀ ω x, Rel c ω x →
      ((runF P 0 O ((List.range' c j).flatMap accW) ω).bind (outW P F)) (some (h, false)) ≤
        cLaw NP hNP ν prog A S j c x (some h) := by
  intro j
  induction j with
  | zero =>
    intro c hc ω x hR
    simp only [List.range'_zero, List.flatMap_nil, runF, PMF.pure_bind, cLaw_zero]
    by_cases hb : Bad P ω
    · rw [show (outW P F ω) (some (h, false)) = 0 from by
        have := out_bad P 0 O F [] ω hb h
        simpa [runF] using this]
      simp
    · simp only [Nat.add_zero] at hc; subst hc
      rw [hfin ω x hR hb, outW, PMF.pure_apply, PMF.pure_apply]
      have hd : ω.dead = false := by
        by_contra hd; exact hb (Or.inl (by simpa using hd))
      have hf : ω.flag = false := by
        by_contra hf; exact hb (Or.inr (by simpa using hf))
      simp [hd, hf]
  | succ j ih =>
    intro c hc ω x hR
    rw [List.range'_succ, List.flatMap_cons, runF_append, PMF.bind_bind, cLaw_succ]
    by_cases hb : Bad P ω
    · have := out_bad P 0 O F (accW c ++ (List.range' (c + 1) j).flatMap accW) ω hb h
      rw [runF_append, PMF.bind_bind] at this
      rw [this]; simp
    · refine hst c (by omega) ω x hR hb _ _ h (fun ω' x' hR' _ => ih (c + 1) (by omega) ω' x' hR') ?_
      intro ω' hb'
      exact out_bad P 0 O F _ ω' hb' h
theorem sim_bridge (F : P.R → Hist w) (T : ℕ) (hst : ∀ c < T, StepRel P O NP hNP ν prog A S accW Rel c)
    (hfin : ∀ ω x, Rel T ω x → ¬ Bad P ω → kO x.1 = some (F ω.r)) (ω₀ : P.St) (x₀ : CSt w NP)
    (h0 : Rel 0 ω₀ x₀) (h : Hist w) :
    (world P 0 O ((List.range T).flatMap accW) ω₀ F) (some (h, false)) ≤
      cLaw NP hNP ν prog A S T 0 x₀ (some h) := by
  unfold world
  rw [List.range_eq_range']
  exact sim_aux P O NP hNP ν prog A S accW Rel F T hst hfin h T 0 (by omega) ω₀ x₀ h0
end sim
end Headline.WSim
end
section
set_option autoImplicit false
namespace Headline.WDoom
open OblivRAM OblivHT OblivHT2 Headline.WOram Headline.WSim Headline.WIdeal Headline.PProc Headline.PRun
variable {w K m₁ m₂ : ℕ}
section doom
variable (P : WPar w K m₁ m₂) (O : Oracle w)
theorem doom_nil (ω : P.St) : Doom P O [] ω ↔ Bad P ω := by
  simp only [Doom, runF, PMF.support_pure, Set.mem_singleton_iff, forall_eq]
end doom
end Headline.WDoom
end
section
set_option autoImplicit false
namespace Headline.HFinal
open OblivRAM OblivRAMLib Headline.WOram Headline.WSched Headline.HSched Headline.WRel Headline.WRelI Headline.Access Headline.Rebuild Headline.PRun Headline.HInst Headline.HBud Headline.RInst Headline.WIdeal Headline.Dict Headline.DView
section inst
variable {w N lam : ℕ} (hX : CombXAStmt) (hC : AccC) (h : Hard w N lam)
attribute [local instance] OptCompactLib.instInhabitedWord in
theorem relA_zero (Q : WOL.Pub w) (O : Oracle w) (A : Adversary w N) (T : ℕ) (L : List Trace) :
    RelA (withR (aJ hX hC h) (pJ hX hC h)) (PbI hX hC h Q) (bpI hX hC h T L)
      (WInst.wpar hX hC h T (WOL.wol (PbI hX hC h Q) A (WInst.n1W hX hC h))) (fun r => r) O
      WOL.glue 0 (WOL.ω₀ (WOL.WR w) (WOL.r₀ L)) (s0, fun _ => Word.zero w, 0) := by
  right
  have hf : ∀ j, (withR (aJ hX hC h) (pJ hX hC h)).full 0 j = false := fun j => by
    show fullR (KK N lam) (0 / (hJ hX hC h).P0) j = false
    rw [Nat.zero_div]; rfl
  refine ⟨fun _ => Word.zero w, fun _ => Word.zero w, [], Regmap.getDS (fun _ => Word.zero w), [], rfl, rfl, rfl,
    rfl, ⟨fun hd => hd rfl, by simp [ctrOf, Word.zero]⟩, rfl, ?_, rfl, ?_, ?_, ?_, ?_, rfl, ?_⟩
  · show 0 = ipI hX hC h 0
    simp [ipI]
  · show GCall.gcnt (fun _ => Word.zero w) ≤ _
    simp [GCall.gcnt, Word.zero]
  · refine ⟨fun _ => Word.zero w, fun _ _ => false, fun _ => (fun _ => none, fun _ => none), fun _ => rfl,
      ?_, fun e he => by simp [WOL.ω₀, WOL.r₀] at he, ?_, fun j _ hj => by rw [hf j] at hj; exact absurd hj Bool.false_ne_true,
      fun j _ hj => by rw [hf j] at hj; exact absurd hj Bool.false_ne_true, trivial⟩
    · have e0 : (bpI hX hC h T L).cDf 0 = 0 := rfl
      have e1 : (bpI hX hC h T L).nEf 0 = 0 := rfl
      rw [e0, e1]
      have := rep_start (fun _ => Word.zero w) (bpI hX hC h T L).lv (bpI hX hC h T L).bB 0
        (by simp [arr]; exact List.Pairwise.nil)
      simpa [arr, WOL.ω₀, WOL.r₀] using this
    · have e1 : (bpI hX hC h T L).nEf 0 = 0 := rfl
      rw [e1]
      exact ⟨by simp [arr]; exact List.Pairwise.nil, fun e _ => by simp [LS, lvM, lvE, tgE, arr],
        fun k e h => by simp [arr] at h, fun i => by simp [lvCnt, arr]⟩
  · intro j _ hj; rw [hf j] at hj; exact absurd hj Bool.false_ne_true
  · intro q hq; simp [WOL.ω₀, WOL.r₀] at hq
  · intro k _; simp [WOL.ω₀, WOL.r₀]
theorem relA_fin (Q : WOL.Pub w) (O : Oracle w) (A : Adversary w N) (T : ℕ) (L : List Trace)
    (ω : (WInst.wpar hX hC h T (WOL.wol (PbI hX hC h Q) A (WInst.n1W hX hC h))).St)
    (x : CSt w (aJ hX hC h).NP)
    (hR : RelA (withR (aJ hX hC h) (pJ hX hC h)) (PbI hX hC h Q) (bpI hX hC h T L)
      (WInst.wpar hX hC h T (WOL.wol (PbI hX hC h Q) A (WInst.n1W hX hC h))) (fun r => r) O
      WOL.glue T ω x)
    (hb : ¬ WSim.Bad (WInst.wpar hX hC h T (WOL.wol (PbI hX hC h Q) A (WInst.n1W hX hC h))) ω) :
    kO x.1 = some (WOL.WR.h ω.r) := by
  rcases hR with hD | ⟨rh, mh, t, ds, bh, hx, hh, -⟩
  · exfalso
    unfold restA at hD
    simp only [show (bpI hX hC h T L).T - T = 0 from Nat.sub_self T, List.range'_zero,
      List.flatMap_nil] at hD
    exact hb ((WDoom.doom_nil _ _ ω).1 hD)
  · obtain ⟨x1, x2⟩ := x
    obtain ⟨h1, c1⟩ := x1
    simp only at hx hh
    subst hx
    rw [← hh]; rfl
end inst
end Headline.HFinal
end
section
set_option autoImplicit false
namespace Headline.Pub
open OblivRAM OblivRAMLib Headline.WOram Headline.WSched Headline.HSched Headline.WRel Headline.WRelI Headline.Access Headline.Rebuild Headline.PRun Headline.HInst Headline.HBud Headline.RInst Headline.WIdeal Headline.PData
section inst
variable {w N lam : ℕ} (hX : CombXAStmt) (hC : AccC) (h : Hard w N lam)
theorem bridge (ht : (N + 1) ^ 4 < Nat.log 2 lam ^ Nat.log 2 lam) (O : Oracle w) (A : Adversary w N)
    (hNL : N ≤ 2 ^ w - 1) {Sim : ℕ → PMF (List Trace)} (B : Adversary w (NPv N lam)) (T : ℕ) (hT : T ≤ 2 ^ w)
    (hS : Close (realExp (MPv hC h) (fPv hC h) B (ipI hX hC h T)) (idealExp Sim B (ipI hX hC h T)) 0)
    (L : List Trace) (hL : L ∈ (Sim (ipI hX hC h T)).support) (hh : Hist w) :
    worldI hX hC h A T 0 O L (some (hh, false)) ≤ cLawI hX hC h O A L T (some hh) := by
  refine WSim.sim_bridge (WI hX hC h A T) O (aJ hX hC h).NP (aJ hX hC h).hNP (νI hX hC h O) (progI hX hC h O) A
    (fun k => L.getD k []) (acc (2 ^ l0 lam) (KK N lam) WOL.glue T) (RelI hX hC h A T L O) WOL.WR.h T ?_ ?_ _ _
    (HFinal.relA_zero hX hC h (WRelQ.QI hX hC h) O A T L) hh
  · intro c hc
    cases hd : due (2 ^ l0 lam) (c + 1)
    · exact OptORAM.optorama_step_noreb hX hC h ht O A hNL B T hT hS L hL c hc hd
    · exact OptORAM.optorama_step_reb hX hC h ht O A hNL B T hT hS L hL c hc hd
  · intro ω x hR hb
    exact HFinal.relA_fin hX hC h (WRelQ.QI hX hC h) O A T L ω x hR hb
end inst
end Headline.Pub
end

-- ===== solution =====
open OblivRAM OblivRAMLib Headline.WOram Headline.WSched Headline.HSched Headline.WRel Headline.WRelI
  Headline.Access Headline.Rebuild Headline.PRun Headline.HInst Headline.HBud Headline.RInst Headline.WIdeal
  Headline.PData
open Headline Headline.Pub

variable {w N lam : ℕ} (hX : CombXAStmt) (hC : AccC) (h : Hard w N lam)

theorem solution (ht : (N + 1) ^ 4 < Nat.log 2 lam ^ Nat.log 2 lam) (O : Oracle w) (A : Adversary w N)
    (hNL : N ≤ 2 ^ w - 1) {Sim : ℕ → PMF (List Trace)} (B : Adversary w (NPv N lam)) (T : ℕ) (hT : T ≤ 2 ^ w)
    (hS : Close (realExp (MPv hC h) (fPv hC h) B (ipI hX hC h T)) (idealExp Sim B (ipI hX hC h T)) 0)
    (L : List Trace) (hL : L ∈ (Sim (ipI hX hC h T)).support) (hh : Hist w) :
    worldI hX hC h A T 0 O L (some (hh, false)) ≤ cLawI hX hC h O A L T (some hh) :=
  @Headline.Pub.bridge w N lam hX hC h ht O A hNL Sim B T hT hS L hL hh
