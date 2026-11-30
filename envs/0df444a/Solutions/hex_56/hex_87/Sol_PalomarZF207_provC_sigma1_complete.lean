-- Prove2me | solution 1 for PalomarZF207.provC_sigma1_complete
-- status  : ACCEPTED   (prove)
-- author  : @fl-39
-- created : 2026-11-30T03:02:31.785136+00:00
-- url     : https://prove2.me/submissions/f5a76ec9-c3a8-4d9d-94ab-0488738ccf92

import Definitions.hex_ad.hex_83.Def_palomar_zf207_history
import Definitions.hex_eb.hex_f3.Def_palomar_zf207_zf
import Definitions.hex_ab.hex_6b.Def_palomar_zf207_calc
import Definitions.hex_13.hex_74.Def_palomar_zf207_internal_prov
import Definitions.hex_25.hex_ed.Def_palomar_zf207_chi_gate
import Theorems.hex_02.hex_64.Thm_PalomarZF207_zf_beta_coding
import Theorems.hex_95.hex_2e.Thm_PalomarZF207_internal_calc_arith_sys
import Theorems.hex_de.hex_5c.Thm_PalomarZF207_provC_num_code_bridge
import Theorems.hex_16.hex_5a.Thm_PalomarZF207_provC_isnum_system
import Theorems.hex_38.hex_3b.Thm_PalomarZF207_provC_sigma1_deriv_lift

open PalomarZF207
open PalomarZF207History
open PalomarZF207Calc
open PalomarZF207Internal
open PalomarZF207ChiGate

namespace SolSigma1Reduce

private structure HilbSys (α : Type) where
  zero : α
  one : α
  ic : α → α → α
  uc : α → α → α
  prov : α → Prop
  mp : ∀ {a b}, prov (ic a b) → prov a → prov b
  gen : ∀ a {b}, prov b → prov (uc a b)
  pc_K : ∀ a b, prov (ic a (ic b a))
  pc_S : ∀ a b c, prov (ic (ic a (ic b c)) (ic (ic a b) (ic a c)))
  pc_Peirce : ∀ a b, prov (ic (ic (ic a b) a) a)
  pc_efq : ∀ a, prov (ic one a)
  ax_h1 : ∀ x y, prov (ic (ic (uc y (ic (uc y x) one)) one) x)
  ax_h2 : ∀ x y z, prov (ic (uc y (uc z x)) (uc z (uc y x)))
  ax_h6 : ∀ x y z, prov (ic (uc y z) (ic (uc y (ic z x)) (uc y x)))

namespace HilbSys
section Ops
variable {α : Type} (S : HilbSys α)

def nc (b : α) : α := S.ic b S.one
def andC (a b : α) : α := S.nc (S.ic a (S.nc b))
def orC (a b : α) : α := S.ic (S.nc a) b
def exC (v b : α) : α := S.nc (S.uc v (S.nc b))
def Vac (v a : α) : Prop := S.prov (S.ic a (S.uc v a))
abbrev ProvCtx (Γ : List α) (a : α) : Prop := S.prov (Γ.foldr S.ic a)
def VacUnder (E0 v a : α) : Prop := S.ProvCtx [E0] (S.ic a (S.uc v a))

theorem pc_I (a : α) : S.prov (S.ic a a) :=
  S.mp (S.mp (S.pc_S a (S.ic a a) a) (S.pc_K a (S.ic a a))) (S.pc_K a a)

theorem pc_B' (a b c : α) : S.prov (S.ic (S.ic b c) (S.ic (S.ic a b) (S.ic a c))) :=
  S.mp (S.mp (S.pc_S (S.ic b c) (S.ic a (S.ic b c)) (S.ic (S.ic a b) (S.ic a c)))
    (S.mp (S.pc_K _ (S.ic b c)) (S.pc_S a b c))) (S.pc_K (S.ic b c) a)

theorem pc_Swap (a b c : α) : S.prov (S.ic (S.ic a (S.ic b c)) (S.ic b (S.ic a c))) :=
  S.mp (S.mp (S.pc_S (S.ic a (S.ic b c)) (S.ic b (S.ic a b)) (S.ic b (S.ic a c)))
    (S.mp (S.mp (S.pc_B' (S.ic a (S.ic b c)) (S.ic (S.ic a b) (S.ic a c)) _)
      (S.pc_B' b (S.ic a b) (S.ic a c))) (S.pc_S a b c)))
    (S.mp (S.pc_K _ (S.ic a (S.ic b c))) (S.pc_K b a))

theorem pc_B (a b c : α) : S.prov (S.ic (S.ic a b) (S.ic (S.ic b c) (S.ic a c))) :=
  S.mp (S.pc_Swap (S.ic b c) (S.ic a b) (S.ic a c)) (S.pc_B' a b c)

theorem pc_B_mp {a b c : α} (h1 : S.prov (S.ic a b)) (h2 : S.prov (S.ic b c)) : S.prov (S.ic a c) :=
  S.mp (S.mp (S.pc_B a b c) h1) h2

theorem ctx_lift {Γ : List α} {a : α} (h : S.prov a) : S.ProvCtx Γ a := by
  induction Γ with | nil => exact h | cons g gs ih => exact S.mp (S.pc_K _ g) ih

theorem pc_lift_imp2 {g x y z : α} (h : S.prov (S.ic x (S.ic y z))) :
    S.prov (S.ic (S.ic g x) (S.ic (S.ic g y) (S.ic g z))) :=
  S.pc_B_mp (S.mp (S.pc_B' g x (S.ic y z)) h) (S.pc_S g y z)

theorem ctx_mp_gen (Γ : List α) (a b : α) :
    S.prov (S.ic (Γ.foldr S.ic (S.ic a b)) (S.ic (Γ.foldr S.ic a) (Γ.foldr S.ic b))) := by
  induction Γ with | nil => exact S.pc_I _ | cons g gs ih => exact S.pc_lift_imp2 ih

theorem ctx_impE {Γ : List α} {a b : α} (h1 : S.ProvCtx Γ (S.ic a b)) (h2 : S.ProvCtx Γ a) : S.ProvCtx Γ b :=
  S.mp (S.mp (S.ctx_mp_gen Γ a b) h1) h2

theorem ctx_impI_gen (Γ : List α) (a b : α) :
    S.prov (S.ic (S.ic a (Γ.foldr S.ic b)) (Γ.foldr S.ic (S.ic a b))) := by
  induction Γ with
  | nil => exact S.pc_I _
  | cons g gs ih => exact S.pc_B_mp (S.pc_Swap a g (gs.foldr S.ic b)) (S.mp (S.pc_B' g _ _) ih)

theorem ctx_impI {Γ : List α} {a b : α} (h : S.ProvCtx (a :: Γ) b) : S.ProvCtx Γ (S.ic a b) :=
  S.mp (S.ctx_impI_gen Γ a b) h

theorem ctx_impE_gen (Γ : List α) (a b : α) :
    S.prov (S.ic (Γ.foldr S.ic (S.ic a b)) (S.ic a (Γ.foldr S.ic b))) := by
  induction Γ with
  | nil => exact S.pc_I _
  | cons g gs ih => exact S.pc_B_mp (S.mp (S.pc_B' g _ _) ih) (S.pc_Swap g a (gs.foldr S.ic b))

theorem ctx_impE_head {Γ : List α} {a b : α} (h : S.ProvCtx Γ (S.ic a b)) : S.ProvCtx (a :: Γ) b :=
  S.mp (S.ctx_impE_gen Γ a b) h

theorem ctx_mem {Γ : List α} {a : α} (h : a ∈ Γ) : S.ProvCtx Γ a := by
  induction Γ with
  | nil => cases h
  | cons g gs ih =>
    cases h with
    | head => exact S.ctx_impE_head (S.ctx_lift (S.pc_I a))
    | tail _ h' => exact S.mp (S.pc_K _ g) (ih h')

theorem ctx_wk {Γ Δ : List α} {a : α} (hsub : ∀ x, x ∈ Γ → x ∈ Δ) (h : S.ProvCtx Γ a) : S.ProvCtx Δ a := by
  induction Γ generalizing a with
  | nil => exact S.ctx_lift h
  | cons g gs ih =>
    exact S.ctx_impE (ih (fun x hx => hsub x (List.mem_cons_of_mem _ hx)) (S.ctx_impI h)) (S.ctx_mem (hsub g List.mem_cons_self))

theorem ctx_cut_list {Δ Γ : List α} {c : α} (h : S.ProvCtx Δ c) (hΔ : ∀ d, d ∈ Δ → S.ProvCtx Γ d) : S.ProvCtx Γ c := by
  induction Δ generalizing c with
  | nil => exact S.ctx_lift h
  | cons d ds ih => exact S.ctx_impE (ih (S.ctx_impI h) (fun x hx => hΔ x (List.mem_cons_of_mem _ hx))) (hΔ d List.mem_cons_self)

theorem ctx_impE_head2 {Γ : List α} {a b c : α} (h : S.ProvCtx Γ (S.ic a (S.ic b c))) : S.ProvCtx (a :: b :: Γ) c :=
  S.ctx_wk (fun x hx => by
    cases hx with
    | head => exact List.mem_cons_of_mem _ List.mem_cons_self
    | tail _ h' =>
      cases h' with
      | head => exact List.mem_cons_self
      | tail _ h'' => exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ h''))
    (S.ctx_impE_head (S.ctx_impE_head h))

theorem ctx_efq {Γ : List α} {a : α} (h : S.ProvCtx Γ S.one) : S.ProvCtx Γ a := S.ctx_impE (S.ctx_lift (S.pc_efq a)) h
theorem ctx_byContra {Γ : List α} {a : α} (h : S.ProvCtx (S.nc a :: Γ) S.one) : S.ProvCtx Γ a :=
  S.ctx_impE (S.ctx_lift (S.pc_Peirce a S.one)) (S.ctx_impI (S.ctx_efq h))
theorem ctx_notI {Γ : List α} {a : α} (h : S.ProvCtx (a :: Γ) S.one) : S.ProvCtx Γ (S.nc a) := S.ctx_impI h
theorem ctx_notE {Γ : List α} {a : α} (hn : S.ProvCtx Γ (S.nc a)) (ha : S.ProvCtx Γ a) : S.ProvCtx Γ S.one := S.ctx_impE hn ha
theorem ctx_dne {Γ : List α} {a : α} (h : S.ProvCtx Γ (S.nc (S.nc a))) : S.ProvCtx Γ a :=
  S.ctx_byContra (S.ctx_notE (S.ctx_wk (fun _ hx => List.mem_cons_of_mem _ hx) h) (S.ctx_mem List.mem_cons_self))
theorem ctx_andI {Γ : List α} {a b : α} (ha : S.ProvCtx Γ a) (hb : S.ProvCtx Γ b) : S.ProvCtx Γ (S.andC a b) :=
  S.ctx_notI (S.ctx_notE (S.ctx_impE (S.ctx_mem List.mem_cons_self) (S.ctx_wk (fun _ hx => List.mem_cons_of_mem _ hx) ha))
    (S.ctx_wk (fun _ hx => List.mem_cons_of_mem _ hx) hb))
theorem ctx_andE1 {Γ : List α} {a b : α} (h : S.ProvCtx Γ (S.andC a b)) : S.ProvCtx Γ a :=
  S.ctx_byContra (S.ctx_notE (S.ctx_wk (fun _ hx => List.mem_cons_of_mem _ hx) h)
    (S.ctx_impI (S.ctx_efq (S.ctx_notE (S.ctx_mem (List.mem_cons_of_mem _ List.mem_cons_self)) (S.ctx_mem List.mem_cons_self)))))
theorem ctx_andE2 {Γ : List α} {a b : α} (h : S.ProvCtx Γ (S.andC a b)) : S.ProvCtx Γ b :=
  S.ctx_byContra (S.ctx_notE (S.ctx_wk (fun _ hx => List.mem_cons_of_mem _ hx) h)
    (S.ctx_impI (S.ctx_mem (List.mem_cons_of_mem _ List.mem_cons_self))))
theorem ctx_orE {Γ : List α} {a b c : α}
    (hor : S.ProvCtx Γ (S.orC a b)) (ha : S.ProvCtx (a :: Γ) c) (hb : S.ProvCtx (b :: Γ) c) : S.ProvCtx Γ c := by
  apply S.ctx_byContra
  have hna : S.ProvCtx (S.nc c :: Γ) (S.nc a) :=
    S.ctx_notI (S.ctx_notE (S.ctx_mem (List.mem_cons_of_mem _ List.mem_cons_self))
      (S.ctx_wk (fun x hx => by cases hx with | head => exact List.mem_cons_self | tail _ h => exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ h)) ha))
  have hnb : S.ProvCtx (S.nc c :: Γ) (S.nc b) :=
    S.ctx_notI (S.ctx_notE (S.ctx_mem (List.mem_cons_of_mem _ List.mem_cons_self))
      (S.ctx_wk (fun x hx => by cases hx with | head => exact List.mem_cons_self | tail _ h => exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ h)) hb))
  exact S.ctx_notE hnb (S.ctx_impE (S.ctx_wk (fun _ hx => List.mem_cons_of_mem _ hx) hor) hna)
theorem pc_impI {a b : α} (h : S.ProvCtx [a] b) : S.prov (S.ic a b) := h
theorem uc_imp (v : α) {a b : α} (h : S.prov (S.ic a b)) : S.prov (S.ic (S.uc v a) (S.uc v b)) :=
  S.mp (S.mp (S.pc_Swap _ _ _) (S.ax_h6 b v a)) (S.gen v h)

theorem uc_gen_ctx (v : α) {Γ : List α} {a : α}
    (hvac : ∀ g, g ∈ Γ → S.Vac v g) (h : S.ProvCtx Γ a) : S.ProvCtx Γ (S.uc v a) := by
  induction Γ generalizing a with
  | nil => exact S.gen v h
  | cons g gs ih =>
    have h1 := ih (fun x hx => hvac x (List.mem_cons_of_mem _ hx)) (S.ctx_impI h)
    have h2 : S.ProvCtx gs (S.ic (S.uc v g) (S.uc v a)) :=
      S.ctx_impE (S.ctx_lift (S.mp (S.pc_Swap _ _ _) (S.ax_h6 a v g))) h1
    exact S.ctx_impE_head (S.ctx_impI (S.ctx_impE (S.ctx_wk (fun _ hx => List.mem_cons_of_mem _ hx) h2)
      (S.ctx_impE (S.ctx_lift (hvac g List.mem_cons_self)) (S.ctx_mem List.mem_cons_self))))

theorem uc_gen_under {E0 v : α} (hE0 : S.Vac v E0) {Γ : List α} {a : α}
    (hvac : ∀ g, g ∈ Γ → S.VacUnder E0 v g) (h : S.ProvCtx (Γ ++ [E0]) a) :
    S.ProvCtx (Γ ++ [E0]) (S.uc v a) := by
  induction Γ generalizing a with
  | nil => exact S.uc_gen_ctx v (fun x hx => by cases hx with | head => exact hE0 | tail _ h => cases h) h
  | cons g gs ih =>
    have h1 := ih (fun x hx => hvac x (List.mem_cons_of_mem _ hx)) (S.ctx_impI h)
    have h2 : S.ProvCtx (gs ++ [E0]) (S.ic (S.uc v g) (S.uc v a)) :=
      S.ctx_impE (S.ctx_lift (S.mp (S.pc_Swap _ _ _) (S.ax_h6 a v g))) h1
    have hvg : S.ProvCtx (g :: (gs ++ [E0])) (S.ic g (S.uc v g)) :=
      S.ctx_wk (fun x hx => by cases hx with | head => exact List.mem_cons_of_mem _ (List.mem_append_right gs List.mem_cons_self) | tail _ h => cases h) (hvac g List.mem_cons_self)
    exact S.ctx_impE_head (S.ctx_impI (S.ctx_impE (S.ctx_wk (fun _ hx => List.mem_cons_of_mem _ hx) h2)
      (S.ctx_impE hvg (S.ctx_mem List.mem_cons_self))))

theorem vacUnder_neg {E0 v a : α} (hE0 : S.Vac v E0) (ha : S.VacUnder E0 v a) : S.VacUnder E0 v (S.nc a) := by
  have h1 : S.ProvCtx [E0] (S.ic (S.nc (S.uc v a)) (S.nc a)) :=
    S.ctx_impI (S.ctx_notI (S.ctx_notE (S.ctx_mem (List.mem_cons_of_mem _ List.mem_cons_self))
      (S.ctx_impE (S.ctx_wk (fun _ hx => List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hx)) ha) (S.ctx_mem List.mem_cons_self))))
  have h2 : S.ProvCtx [E0] (S.ic (S.uc v (S.nc (S.uc v a))) (S.uc v (S.nc a))) :=
    S.ctx_impE (S.ctx_lift (S.mp (S.pc_Swap _ _ _) (S.ax_h6 (S.nc a) v (S.nc (S.uc v a)))))
      (S.uc_gen_ctx v (fun x hx => by cases hx with | head => exact hE0 | tail _ h => cases h) h1)
  have h3 : S.prov (S.ic (S.nc a) (S.uc v (S.nc (S.uc v a)))) :=
    S.pc_impI (S.ctx_byContra (S.ctx_notE (S.ctx_mem (List.mem_cons_of_mem _ List.mem_cons_self))
      (S.ctx_impE (S.ctx_lift (S.ax_h1 a v)) (S.ctx_mem List.mem_cons_self))))
  exact S.ctx_impI (S.ctx_impE (S.ctx_wk (fun _ hx => List.mem_cons_of_mem _ hx) h2)
    (S.ctx_impE (S.ctx_lift h3) (S.ctx_mem List.mem_cons_self)))

theorem vacUnder_ic {E0 v a b : α} (hE0 : S.Vac v E0) (ha : S.VacUnder E0 v a) (hb : S.VacUnder E0 v b) :
    S.VacUnder E0 v (S.ic a b) := by
  have hna := S.vacUnder_neg hE0 ha
  apply S.ctx_impI
  have hcase : S.ProvCtx [S.ic a b, E0] (S.orC (S.nc a) b) :=
    S.ctx_impI (S.ctx_impE (S.ctx_mem (List.mem_cons_of_mem _ List.mem_cons_self)) (S.ctx_dne (S.ctx_mem List.mem_cons_self)))
  refine S.ctx_orE hcase ?_ ?_
  · have h1 : S.ProvCtx [S.nc a, S.ic a b, E0] (S.uc v (S.nc a)) :=
      S.ctx_impE (S.ctx_wk (fun _ hx => List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hx)) hna) (S.ctx_mem List.mem_cons_self)
    have h2 : S.prov (S.ic (S.nc a) (S.ic a b)) :=
      S.pc_impI (S.ctx_impI (S.ctx_efq (S.ctx_notE (S.ctx_mem (List.mem_cons_of_mem _ List.mem_cons_self)) (S.ctx_mem List.mem_cons_self))))
    exact S.ctx_impE (S.ctx_lift (S.uc_imp v h2)) h1
  · have h1 : S.ProvCtx [b, S.ic a b, E0] (S.uc v b) :=
      S.ctx_impE (S.ctx_wk (fun _ hx => List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hx)) hb) (S.ctx_mem List.mem_cons_self)
    exact S.ctx_impE (S.ctx_lift (S.uc_imp v (S.pc_K b a))) h1

theorem vacUnder_and {E0 v a b : α} (hE0 : S.Vac v E0) (ha : S.VacUnder E0 v a) (hb : S.VacUnder E0 v b) :
    S.VacUnder E0 v (S.andC a b) := S.vacUnder_neg hE0 (S.vacUnder_ic hE0 ha (S.vacUnder_neg hE0 hb))

theorem vacUnder_uc {E0 v w a : α} (hE0 : S.Vac w E0) (ha : S.VacUnder E0 v a) : S.VacUnder E0 v (S.uc w a) := by
  have h1 : S.ProvCtx [E0] (S.ic (S.uc w a) (S.uc w (S.uc v a))) :=
    S.ctx_impE (S.ctx_lift (S.mp (S.pc_Swap _ _ _) (S.ax_h6 (S.uc v a) w a)))
      (S.uc_gen_ctx w (fun x hx => by cases hx with | head => exact hE0 | tail _ h => cases h) ha)
  exact S.ctx_impI (S.ctx_impE (S.ctx_lift (S.ax_h2 a w v))
    (S.ctx_impE (S.ctx_wk (fun _ hx => List.mem_cons_of_mem _ hx) h1) (S.ctx_mem List.mem_cons_self)))

theorem vacUnder_ex {E0 v w a : α} (hE0v : S.Vac v E0) (hE0w : S.Vac w E0) (ha : S.VacUnder E0 v a) :
    S.VacUnder E0 v (S.exC w a) := S.vacUnder_neg hE0v (S.vacUnder_uc hE0w (S.vacUnder_neg hE0v ha))

theorem ex_elim_under {E0 v : α} (hE0 : S.Vac v E0) {Γ : List α} {a c : α}
    (hvac : ∀ g, g ∈ Γ → S.VacUnder E0 v g) (hvacC : S.VacUnder E0 v c)
    (hex : S.ProvCtx (Γ ++ [E0]) (S.exC v a)) (hbody : S.ProvCtx (a :: (Γ ++ [E0])) c) :
    S.ProvCtx (Γ ++ [E0]) c := by
  apply S.ctx_byContra
  have hna : S.ProvCtx ((S.nc c :: Γ) ++ [E0]) (S.nc a) :=
    S.ctx_notI (S.ctx_notE (S.ctx_mem (List.mem_cons_of_mem _ List.mem_cons_self))
      (S.ctx_wk (fun x hx => by cases hx with | head => exact List.mem_cons_self | tail _ h => exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ h)) hbody))
  have huc : S.ProvCtx ((S.nc c :: Γ) ++ [E0]) (S.uc v (S.nc a)) :=
    S.uc_gen_under hE0 (fun x hx => by cases hx with | head => exact S.vacUnder_neg hE0 hvacC | tail _ h => exact hvac x h) hna
  exact S.ctx_notE (S.ctx_wk (fun _ hx => List.mem_cons_of_mem _ hx) hex) huc

theorem ex_imp_under {E0 v : α} (hE0 : S.Vac v E0) {Γ : List α} {a b : α}
    (hvac : ∀ g, g ∈ Γ → S.VacUnder E0 v g) (h : S.ProvCtx (a :: (Γ ++ [E0])) b) :
    S.ProvCtx (Γ ++ [E0]) (S.ic (S.exC v a) (S.exC v b)) := by
  apply S.ctx_impI; apply S.ctx_notI
  have hnb_imp : S.ProvCtx (Γ ++ [E0]) (S.ic (S.nc b) (S.nc a)) :=
    S.ctx_impI (S.ctx_notI (S.ctx_notE (S.ctx_mem (List.mem_cons_of_mem _ List.mem_cons_self))
      (S.ctx_wk (fun x hx => by cases hx with | head => exact List.mem_cons_self | tail _ h' => exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ h')) h)))
  have huc_imp : S.ProvCtx (Γ ++ [E0]) (S.ic (S.uc v (S.nc b)) (S.uc v (S.nc a))) :=
    S.ctx_impE (S.ctx_lift (S.mp (S.pc_Swap _ _ _) (S.ax_h6 (S.nc a) v (S.nc b))))
      (S.uc_gen_under hE0 hvac hnb_imp)
  exact S.ctx_notE (S.ctx_mem (List.mem_cons_of_mem _ List.mem_cons_self))
    (S.ctx_impE (S.ctx_wk (fun _ hx => List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hx)) huc_imp) (S.ctx_mem List.mem_cons_self))

end Ops
end HilbSys

private theorem eval_congr_bound {V : Type} (E : V → V → Prop) :
    ∀ (f : Formula) (n : Nat) (s1 s2 : Nat → V),
      Bound f n → (∀ i, i < n → s1 i = s2 i) → (eval E f s1 ↔ eval E f s2)
  | .bot, _, _, _, _, _ => Iff.rfl
  | .mem i j, _, _, _, ⟨hi, hj⟩, h => by simp [eval, h i hi, h j hj]
  | .eq i j, _, _, _, ⟨hi, hj⟩, h => by simp [eval, h i hi, h j hj]
  | .and a b, n, s1, s2, ⟨ha, hb⟩, h => and_congr (eval_congr_bound E a n s1 s2 ha h) (eval_congr_bound E b n s1 s2 hb h)
  | .or a b, n, s1, s2, ⟨ha, hb⟩, h => or_congr (eval_congr_bound E a n s1 s2 ha h) (eval_congr_bound E b n s1 s2 hb h)
  | .imp a b, n, s1, s2, ⟨ha, hb⟩, h => imp_congr (eval_congr_bound E a n s1 s2 ha h) (eval_congr_bound E b n s1 s2 hb h)
  | .all a, n, s1, s2, ha, h => forall_congr' fun x =>
      eval_congr_bound E a (n + 1) (pushValue s1 x) (pushValue s2 x) ha (fun i hi => by
        cases i with | zero => rfl | succ k => exact h k (Nat.lt_of_succ_lt_succ hi))
  | .ex a, n, s1, s2, ha, h => exists_congr fun x =>
      eval_congr_bound E a (n + 1) (pushValue s1 x) (pushValue s2 x) ha (fun i hi => by
        cases i with | zero => rfl | succ k => exact h k (Nat.lt_of_succ_lt_succ hi))

private theorem eval_rename {V : Type} (E : V → V → Prop) :
    ∀ (f : Formula) (r : Nat → Nat) (s : Nat → V),
      eval E (rename r f) s ↔ eval E f (fun i => s (r i))
  | .bot, _, _ => Iff.rfl
  | .mem _ _, _, _ => Iff.rfl
  | .eq _ _, _, _ => Iff.rfl
  | .and a b, r, s => and_congr (eval_rename E a r s) (eval_rename E b r s)
  | .or a b, r, s => or_congr (eval_rename E a r s) (eval_rename E b r s)
  | .imp a b, r, s => imp_congr (eval_rename E a r s) (eval_rename E b r s)
  | .all a, r, s => forall_congr' fun x => by
      rw [eval_rename E a (lift r) (pushValue s x)]
      have h : (fun i => pushValue s x (lift r i)) = pushValue (fun i => s (r i)) x := by funext i; cases i <;> rfl
      rw [h]
  | .ex a, r, s => exists_congr fun x => by
      rw [eval_rename E a (lift r) (pushValue s x)]
      have h : (fun i => pushValue s x (lift r i)) = pushValue (fun i => s (r i)) x := by funext i; cases i <;> rfl
      rw [h]

private theorem rename_congr : ∀ (f : Formula) (n : Nat) (σ τ : Nat → Nat),
    Bound f n → (∀ i, i < n → σ i = τ i) → rename σ f = rename τ f
  | .bot, _, _, _, _, _ => rfl
  | .mem i j, _, _, _, ⟨hi, hj⟩, h => by simp [rename, h i hi, h j hj]
  | .eq i j, _, _, _, ⟨hi, hj⟩, h => by simp [rename, h i hi, h j hj]
  | .and a b, n, σ, τ, ⟨ha, hb⟩, h => by simp [rename, rename_congr a n σ τ ha h, rename_congr b n σ τ hb h]
  | .or a b, n, σ, τ, ⟨ha, hb⟩, h => by simp [rename, rename_congr a n σ τ ha h, rename_congr b n σ τ hb h]
  | .imp a b, n, σ, τ, ⟨ha, hb⟩, h => by simp [rename, rename_congr a n σ τ ha h, rename_congr b n σ τ hb h]
  | .all a, n, σ, τ, ha, h => by
      simp only [rename]; congr 1
      exact rename_congr a (n + 1) _ _ ha (fun i hi => by cases i with | zero => rfl | succ k => simp [lift, h k (Nat.lt_of_succ_lt_succ hi)])
  | .ex a, n, σ, τ, ha, h => by
      simp only [rename]; congr 1
      exact rename_congr a (n + 1) _ _ ha (fun i hi => by cases i with | zero => rfl | succ k => simp [lift, h k (Nat.lt_of_succ_lt_succ hi)])

private theorem rename_id : ∀ (f : Formula), rename id f = f
  | .bot => rfl
  | .mem _ _ => rfl
  | .eq _ _ => rfl
  | .and a b => by simp [rename, rename_id a, rename_id b]
  | .or a b => by simp [rename, rename_id a, rename_id b]
  | .imp a b => by simp [rename, rename_id a, rename_id b]
  | .all a => by
      simp only [rename]; congr 1
      have h : lift id = id := by funext i; cases i <;> rfl
      rw [h, rename_id a]
  | .ex a => by
      simp only [rename]; congr 1
      have h : lift id = id := by funext i; cases i <;> rfl
      rw [h, rename_id a]

private theorem bound_mono : ∀ (f : Formula) {m n : Nat}, Bound f m → m ≤ n → Bound f n
  | .bot, _, _, _, _ => trivial
  | .mem _ _, _, _, ⟨h1, h2⟩, hle => ⟨Nat.lt_of_lt_of_le h1 hle, Nat.lt_of_lt_of_le h2 hle⟩
  | .eq _ _, _, _, ⟨h1, h2⟩, hle => ⟨Nat.lt_of_lt_of_le h1 hle, Nat.lt_of_lt_of_le h2 hle⟩
  | .and a b, _, _, ⟨h1, h2⟩, hle => ⟨bound_mono a h1 hle, bound_mono b h2 hle⟩
  | .or a b, _, _, ⟨h1, h2⟩, hle => ⟨bound_mono a h1 hle, bound_mono b h2 hle⟩
  | .imp a b, _, _, ⟨h1, h2⟩, hle => ⟨bound_mono a h1 hle, bound_mono b h2 hle⟩
  | .all a, _, _, h1, hle => bound_mono a h1 (Nat.succ_le_succ hle)
  | .ex a, _, _, h1, hle => bound_mono a h1 (Nat.succ_le_succ hle)

private theorem bound_rename : ∀ (f : Formula) (m n : Nat) (σ : Nat → Nat),
    Bound f m → (∀ i, i < m → σ i < n) → Bound (rename σ f) n
  | .bot, _, _, _, _, _ => trivial
  | .mem i j, _, _, _, ⟨h1, h2⟩, h => ⟨h i h1, h j h2⟩
  | .eq i j, _, _, _, ⟨h1, h2⟩, h => ⟨h i h1, h j h2⟩
  | .and a b, m, n, σ, ⟨h1, h2⟩, h => ⟨bound_rename a m n σ h1 h, bound_rename b m n σ h2 h⟩
  | .or a b, m, n, σ, ⟨h1, h2⟩, h => ⟨bound_rename a m n σ h1 h, bound_rename b m n σ h2 h⟩
  | .imp a b, m, n, σ, ⟨h1, h2⟩, h => ⟨bound_rename a m n σ h1 h, bound_rename b m n σ h2 h⟩
  | .all a, m, n, σ, h1, h => bound_rename a (m + 1) (n + 1) (lift σ) h1 (fun i hi => by
      cases i with | zero => exact Nat.zero_lt_succ _ | succ k => exact Nat.succ_lt_succ (h k (Nat.lt_of_succ_lt_succ hi)))
  | .ex a, m, n, σ, h1, h => bound_rename a (m + 1) (n + 1) (lift σ) h1 (fun i hi => by
      cases i with | zero => exact Nat.zero_lt_succ _ | succ k => exact Nat.succ_lt_succ (h k (Nat.lt_of_succ_lt_succ hi)))

private theorem bound_fEmpty (a n : Nat) (ha : a < n) : Bound (fEmpty a) n := by simp [fEmpty, fNot, Bound]; omega
private theorem bound_fSucc (a b n : Nat) (ha : a < n) (hb : b < n) : Bound (fSucc a b) n := by simp [fSucc, fIff, Bound]; omega
private theorem bound_fDomE (e x n : Nat) (he : e < n) (hx : x < n) : Bound (fDomE e x) n := by
  simp [fDomE, fIsTransE, fMemE, fTag, fSing, fIff, fNot, Bound]; omega
private theorem bound_fNum_local : ∀ (k a n : Nat), a < n → Bound (fNum k a) n
  | 0, _, _, ha => bound_fEmpty _ _ ha
  | k + 1, _, _, ha => ⟨bound_fNum_local k 0 _ (by omega), bound_fSucc 0 _ _ (by omega) (by omega)⟩

private def C_empty : Nat := chi [10] (fEmpty 0)
private def D_lbl (v : Nat) : Nat := chi [v, 10] (fDomE 1 0)
private def Eq_lbl (v w : Nat) : Nat := chi [v, w, 10] (fEqE 2 0 1)

private theorem chi_J_trans_1_swap (f : Formula) (hf : Bound f 1) (u v : Nat) :
    chi [u, v, 10] (J_trans 2 (rename (fun _ => 1) f)) = chi [v, 10] (J_trans 1 f) ∧
    chi [u, v, 10] (J_trans 2 f) = chi [u, 10] (J_trans 1 f) := by
  constructor
  · let r : Nat → Nat := fun i => if i = 0 then 1 else 2
    have hren : rename r (J_trans 1 f) = J_trans 2 (rename (fun _ => 1) f) := by
      rw [provC_num_code_bridge.2.2.1 f r 1]
      exact congrArg (J_trans 2) (rename_congr f 1 r (fun _ => 1) hf (fun i hi => by
        have : i = 0 := by omega
        subst this; rfl))
    rw [← hren]
    exact provC_num_code_bridge.2.1 (J_trans 1 f) [v, 10] [u, v, 10] r
      (provC_num_code_bridge.2.2.2.1 f 1 2 (bound_mono f hf (by omega)) (by omega))
      (fun i hi => by match i with | 0 => rfl | 1 => rfl | _ + 2 => simp at hi; omega)
      (fun i hi => by match i with | 0 => simp [r] | 1 => simp [r] | _ + 2 => simp at hi; omega)
  · let r : Nat → Nat := fun i => if i = 0 then 0 else 2
    have hren : rename r (J_trans 1 f) = J_trans 2 f := by
      rw [provC_num_code_bridge.2.2.1 f r 1]
      exact congrArg (J_trans 2) (by
        rw [rename_congr f 1 r id hf (fun i hi => by
          have : i = 0 := by omega
          subst this; rfl), rename_id])
    rw [← hren]
    exact provC_num_code_bridge.2.1 (J_trans 1 f) [u, 10] [u, v, 10] r
      (provC_num_code_bridge.2.2.2.1 f 1 2 (bound_mono f hf (by omega)) (by omega))
      (fun i hi => by match i with | 0 => rfl | 1 => rfl | _ + 2 => simp at hi; omega)
      (fun i hi => by match i with | 0 => simp [r] | 1 => simp [r] | _ + 2 => simp at hi; omega)

private theorem zf_valid_swap_1 (f : Formula) (hf : Bound f 1) :
    ∀ (V' : Type) (E' : V' → V' → Prop), Nonempty V' → Model E' → ∀ s : Nat → V',
      eval E' (.imp (.eq 0 1) (.imp (rename (fun _ => 1) f) f)) s := by
  intro V' E' _ _ s heq h1
  have h01 : s 0 = s 1 := heq
  rw [eval_rename] at h1
  exact (eval_congr_bound E' f 1 (fun _ => s 1) s hf (fun i hi => by
    have : i = 0 := by omega
    subst this; exact h01.symm)).mp h1

private theorem chi_imp (env : List Nat) (a b : Formula) : chi env (.imp a b) = Ic (chi env a) (chi env b) := rfl
private theorem J_trans_imp (e : Nat) (a b : Formula) : J_trans e (.imp a b) = .imp (J_trans e a) (J_trans e b) := rfl
private theorem J_trans_eq (e i j : Nat) : J_trans e (.eq i j) = fEqE e i j := rfl

section ReduceCtx
variable (V : Type) (E : V → V → Prop) (hNE : Nonempty V) (hM : Model E)
include hNE hM

private abbrev NatV := { x : V // NatObject E x }

private theorem add_uniq {a b c1 c2 : V} (h1 : PalomarZF207History.Add E a b c1) (h2 : PalomarZF207History.Add E a b c2) : c1 = c2 :=
  (internal_calc_arith_sys V E hNE hM).2.2.2.2.1.2.2.2.2.2.1 a b c1 c2 h1 h2
private theorem mul_uniq {a b c1 c2 : V} (h1 : PalomarZF207History.Mul E a b c1) (h2 : PalomarZF207History.Mul E a b c2) : c1 = c2 :=
  (internal_calc_arith_sys V E hNE hM).2.2.2.2.1.2.2.2.2.2.2.2.2.2.1 a b c1 c2 h1 h2
private theorem cantor_uniq {a b z1 z2 : V} (h1 : Cantor E a b z1) (h2 : Cantor E a b z2) : z1 = z2 :=
  (internal_calc_arith_sys V E hNE hM).2.2.2.2.1.2.2.2.2.2.2.2.2.2.2.2.2.2.1 a b z1 z2 h1 h2

private noncomputable def numV (m : Nat) : NatV V E :=
  let h := (internal_calc_arith_sys V E hNE hM).2.2.2.2.1.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 m
  ⟨Classical.choose h, (Classical.choose_spec h).1⟩
private theorem numV_spec (m : Nat) : Numeral E m (numV V E hNE hM m).val :=
  (Classical.choose_spec ((internal_calc_arith_sys V E hNE hM).2.2.2.2.1.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 m)).2
private theorem numeral_uniq (m : Nat) {x y : V} (hx : Numeral E m x) (hy : Numeral E m y) : x = y :=
  (internal_calc_arith_sys V E hNE hM).2.2.2.2.1.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 m x y hx hy
private theorem numeral_eq_numV {m : Nat} {x : V} (hx : Numeral E m x) : x = (numV V E hNE hM m).val :=
  numeral_uniq V E hNE hM m hx (numV_spec V E hNE hM m)

private noncomputable def icV (a b : NatV V E) : NatV V E :=
  let h := ((internal_calc_arith_sys V E hNE hM).2.2.2.2.1.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 a.val b.val a.2 b.2).1
  ⟨Classical.choose h, (Classical.choose_spec h).1⟩
private theorem icV_spec (a b : NatV V E) : CalcIc E a.val b.val (icV V E hNE hM a b).val :=
  (Classical.choose_spec ((internal_calc_arith_sys V E hNE hM).2.2.2.2.1.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 a.val b.val a.2 b.2).1).2
private noncomputable def ucV (a b : NatV V E) : NatV V E :=
  let h := ((internal_calc_arith_sys V E hNE hM).2.2.2.2.1.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 a.val b.val a.2 b.2).2.1
  ⟨Classical.choose h, (Classical.choose_spec h).1⟩
private theorem ucV_spec (a b : NatV V E) : CalcUc E a.val b.val (ucV V E hNE hM a b).val :=
  (Classical.choose_spec ((internal_calc_arith_sys V E hNE hM).2.2.2.2.1.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 a.val b.val a.2 b.2).2.1).2
private noncomputable def ncV (a : NatV V E) : NatV V E := icV V E hNE hM a (numV V E hNE hM 1)
private theorem ncV_spec (a : NatV V E) : CalcNc E a.val (ncV V E hNE hM a).val :=
  ⟨(numV V E hNE hM 1).val, numV_spec V E hNE hM 1, icV_spec V E hNE hM a (numV V E hNE hM 1)⟩

private theorem calcIc_uniq {a b r1 r2 : V} (h1 : CalcIc E a b r1) (h2 : CalcIc E a b r2) : r1 = r2 := by
  obtain ⟨p1, f1, hp1, hf1, hm1⟩ := h1; obtain ⟨p2, f2, hp2, hf2, hm2⟩ := h2
  have hp := cantor_uniq V E hNE hM hp1 hp2; have hf := numeral_uniq V E hNE hM 4 hf1 hf2
  subst hp; subst hf; exact mul_uniq V E hNE hM hm1 hm2
private theorem calcUc_uniq {a b r1 r2 : V} (h1 : CalcUc E a b r1) (h2 : CalcUc E a b r2) : r1 = r2 := by
  obtain ⟨p1, f1, q1, t1, hp1, hf1, hm1, ht1, ha1⟩ := h1; obtain ⟨p2, f2, q2, t2, hp2, hf2, hm2, ht2, ha2⟩ := h2
  have hp := cantor_uniq V E hNE hM hp1 hp2; have hf := numeral_uniq V E hNE hM 4 hf1 hf2
  subst hp; subst hf
  have hq := mul_uniq V E hNE hM hm1 hm2; have ht := numeral_uniq V E hNE hM 2 ht1 ht2
  subst hq; subst ht; exact add_uniq V E hNE hM ha1 ha2
private theorem calcNc_uniq {a r1 r2 : V} (h1 : CalcNc E a r1) (h2 : CalcNc E a r2) : r1 = r2 := by
  obtain ⟨o1, ho1, hi1⟩ := h1; obtain ⟨o2, ho2, hi2⟩ := h2
  have ho := numeral_uniq V E hNE hM 1 ho1 ho2; subst ho; exact calcIc_uniq V E hNE hM hi1 hi2

private theorem icV_num (a b : Nat) : icV V E hNE hM (numV V E hNE hM a) (numV V E hNE hM b) = numV V E hNE hM (Ic a b) :=
  Subtype.ext (calcIc_uniq V E hNE hM (icV_spec V E hNE hM _ _)
    ((internal_calc_arith_sys V E hNE hM).2.2.2.2.1.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 a b _ _ _
      (numV_spec V E hNE hM a) (numV_spec V E hNE hM b) (numV_spec V E hNE hM (Ic a b))))
private theorem ucV_num (a b : Nat) : ucV V E hNE hM (numV V E hNE hM a) (numV V E hNE hM b) = numV V E hNE hM (Uc a b) :=
  Subtype.ext (calcUc_uniq V E hNE hM (ucV_spec V E hNE hM _ _)
    ((internal_calc_arith_sys V E hNE hM).2.2.2.2.1.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2 a b _ _ _
      (numV_spec V E hNE hM a) (numV_spec V E hNE hM b) (numV_spec V E hNE hM (Uc a b))))

private noncomputable def hilbSysV : HilbSys (NatV V E) where
  zero := numV V E hNE hM 0
  one := numV V E hNE hM 1
  ic := icV V E hNE hM
  uc := ucV V E hNE hM
  prov := fun x => InternalProvC E x.val
  mp := fun {a b} h1 h2 => zf_beta_coding.2.2.1 V E hNE hM a.val b.val _ b.2 (icV_spec V E hNE hM a b) h1 h2
  gen := fun a {b} h => zf_beta_coding.2.2.2 V E hNE hM a.val b.val _ a.2 (ucV V E hNE hM a b).2 (ucV_spec V E hNE hM a b) h
  pc_K := fun a b => (internal_calc_arith_sys V E hNE hM).2.2.2.2.2.1 a.val b.val _ _ a.2 b.2 (icV_spec V E hNE hM b a) (icV_spec V E hNE hM a _)
  pc_S := fun a b c => (internal_calc_arith_sys V E hNE hM).2.2.2.2.2.2.1 a.val b.val c.val _ _ _ _ _ _ a.2 b.2 c.2
      (icV_spec V E hNE hM b c) (icV_spec V E hNE hM a _) (icV_spec V E hNE hM a b) (icV_spec V E hNE hM a c) (icV_spec V E hNE hM _ _) (icV_spec V E hNE hM _ _)
  pc_Peirce := fun a b => (internal_calc_arith_sys V E hNE hM).2.2.2.2.2.2.2.1 a.val b.val _ _ _ a.2 b.2
      (icV_spec V E hNE hM a b) (icV_spec V E hNE hM _ a) (icV_spec V E hNE hM _ a)
  pc_efq := fun a => (internal_calc_arith_sys V E hNE hM).2.2.2.2.2.2.2.2.1 _ a.val _ (numV_spec V E hNE hM 1) a.2 (icV_spec V E hNE hM (numV V E hNE hM 1) a)
  ax_h1 := fun x y => zf_beta_coding.2.1 V E hNE hM _ (icV V E hNE hM _ x).2
      (Or.inr (Or.inr (Or.inl ⟨x.val, y.val, x.2, y.2, _, _, _, _, ucV_spec V E hNE hM y x, ncV_spec V E hNE hM _, ucV_spec V E hNE hM y _, ncV_spec V E hNE hM _, icV_spec V E hNE hM _ x⟩)))
  ax_h2 := fun x y z => zf_beta_coding.2.1 V E hNE hM _ (icV V E hNE hM _ _).2
      (Or.inr (Or.inr (Or.inr (Or.inl ⟨x.val, y.val, z.val, x.2, y.2, z.2, _, _, _, _, ucV_spec V E hNE hM z x, ucV_spec V E hNE hM y _, ucV_spec V E hNE hM y x, ucV_spec V E hNE hM z _, icV_spec V E hNE hM _ _⟩))))
  ax_h6 := fun x y z => zf_beta_coding.2.1 V E hNE hM _ (icV V E hNE hM _ _).2
      (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨x.val, y.val, z.val, x.2, y.2, z.2, _, _, _, _, _, ucV_spec V E hNE hM y z, icV_spec V E hNE hM z x, ucV_spec V E hNE hM y _, ucV_spec V E hNE hM y x, icV_spec V E hNE hM _ _, icV_spec V E hNE hM _ _⟩))))))))

private theorem andCV_num (a b : Nat) : (hilbSysV V E hNE hM).andC (numV V E hNE hM a) (numV V E hNE hM b) = numV V E hNE hM (AndC a b) := by
  dsimp only [HilbSys.andC, HilbSys.nc, hilbSysV]; rw [icV_num, icV_num, icV_num]; rfl
private theorem exCV_num (v a : Nat) : (hilbSysV V E hNE hM).exC (numV V E hNE hM v) (numV V E hNE hM a) = numV V E hNE hM (ExC v a) := by
  dsimp only [HilbSys.exC, HilbSys.nc, hilbSysV]; rw [icV_num, ucV_num, icV_num]; rfl
private theorem foldr_icV_num : ∀ (L : List Nat) (a : Nat),
    (L.map (numV V E hNE hM)).foldr (hilbSysV V E hNE hM).ic (numV V E hNE hM a) = numV V E hNE hM (L.foldr Ic a)
  | [], _ => rfl
  | g :: gs, a => by simp only [List.map_cons, List.foldr_cons]; rw [foldr_icV_num gs a]; exact icV_num V E hNE hM g _

private noncomputable def C_emptyV : NatV V E := numV V E hNE hM C_empty
private noncomputable def D_lblV (v : Nat) : NatV V E := numV V E hNE hM (D_lbl v)
private noncomputable def Eq_lblV (v w : Nat) : NatV V E := numV V E hNE hM (Eq_lbl v w)

private theorem vac_chi (env : List Nat) (henv : ∀ x, x ∈ env → 10 ≤ x)
    (θ : Formula) (hθ : Bound θ env.length) (v : Nat) (hv : 10 ≤ v) (hvnot : v ∉ env) :
    (hilbSysV V E hNE hM).Vac (numV V E hNE hM v) (numV V E hNE hM (chi env θ)) := by
  have hpr := provC_num_code_bridge.2.2.2.2.2.1 V E hNE hM env henv θ hθ v hv hvnot
    (numV V E hNE hM (Ic (chi env θ) (Uc v (chi env θ)))).val (numV_spec V E hNE hM _)
  change InternalProvC E _
  dsimp only [hilbSysV]; rw [ucV_num, icV_num]; exact hpr

private theorem zf_to_V_ctx (env : List Nat) (henv : ∀ x, x ∈ env → 11 ≤ x)
    (φ : Formula) (hφ : Bound φ env.length)
    (hvalid : ∀ (V' : Type) (E' : V' → V' → Prop), Nonempty V' → Model E' → ∀ s : Nat → V', eval E' φ s) :
    (hilbSysV V E hNE hM).ProvCtx (env.map (D_lblV V E hNE hM) ++ [C_emptyV V E hNE hM])
      (numV V E hNE hM (chi (env ++ [10]) (J_trans env.length φ))) := by
  let L : List Nat := env.map (fun w => chi [w, 10] (fDomE 1 0)) ++ [chi [10] (fEmpty 0)]
  have hpr := provC_num_code_bridge.2.2.2.2.2.2.1 V E hNE hM env henv φ hφ hvalid
    (numV V E hNE hM (L.foldr Ic (chi (env ++ [10]) (J_trans env.length φ)))).val (numV_spec V E hNE hM _)
  have hmap : L.map (numV V E hNE hM) = env.map (D_lblV V E hNE hM) ++ [C_emptyV V E hNE hM] := by
    simp only [L, List.map_append, List.map_map, List.map_cons, List.map_nil]; rfl
  change InternalProvC E _
  rw [← hmap, foldr_icV_num V E hNE hM L]
  exact hpr

private theorem zf_swap_1 (f : Formula) (hf : Bound f 1) (u v : Nat) (hu : 11 ≤ u) (hv : 11 ≤ v) :
    (hilbSysV V E hNE hM).ProvCtx
      [Eq_lblV V E hNE hM u v, numV V E hNE hM (chi [v, 10] (J_trans 1 f)),
       D_lblV V E hNE hM u, D_lblV V E hNE hM v, C_emptyV V E hNE hM]
      (numV V E hNE hM (chi [u, 10] (J_trans 1 f))) := by
  let φ : Formula := .imp (.eq 0 1) (.imp (rename (fun _ => 1) f) f)
  have hφb : Bound φ 2 :=
    ⟨⟨by omega, by omega⟩,
     bound_rename f 1 2 (fun _ => 1) hf (fun _ _ => by omega),
     bound_mono f hf (by omega)⟩
  have h := zf_to_V_ctx V E hNE hM [u, v] (fun x hx => by simp at hx; rcases hx with rfl | rfl <;> omega)
    φ hφb (zf_valid_swap_1 f hf)
  simp only [List.length_cons, List.length_nil, List.cons_append, List.nil_append, List.map_cons, List.map_nil] at h
  have hchi : chi [u, v, 10] (J_trans 2 φ) = Ic (Eq_lbl u v) (Ic (chi [v, 10] (J_trans 1 f)) (chi [u, 10] (J_trans 1 f))) := by
    dsimp only [φ]
    rw [J_trans_imp, J_trans_eq, J_trans_imp, chi_imp, chi_imp]
    have ⟨h1, h2⟩ := chi_J_trans_1_swap f hf u v
    rw [h1, h2]; rfl
  rw [hchi, ← icV_num V E hNE hM, ← icV_num V E hNE hM] at h
  exact (hilbSysV V E hNE hM).ctx_impE_head2 h

set_option linter.constructorNameAsVariable false in
private theorem main_proof_gen (n : Nat) (fA : Formula) (hfA1 : Bound fA 1)
    (cOut : Nat)
    (hcOut : cOut = Uc 10 (Ic C_empty
      (ExC 11 (AndC (D_lbl 11)
        (AndC (chi [11, 10] (J_trans 1 (fNum n 0))) (chi [11, 10] (J_trans 1 fA)))))))
    (hlift : ∀ (n11 n12 : V → V) (isNum : Nat → V → V) (fP : Formula) (ps : Nat → V),
        Bound fP 11 →
        (∀ k, NatObject E k → NatObject E (n11 k) ∧ NatObject E (n12 k)) →
        (∀ k r11 r12, NatObject E k →
          (eval E fP (pushValue (pushValue (pushValue ps k) r11) r12) ↔
            NatObject E r11 ∧ NatObject E r12 ∧ r11 = n11 k ∧ r12 = n12 k)) →
        (∀ v : Nat, 14 ≤ v → ∀ k, NatObject E k →
          NatObject E (isNum v k) ∧
          ∃ v11 d11 eq11v a1 a2 n2 u2,
            Numeral E 11 v11 ∧ Numeral E (chi [11, 10] (fDomE 1 0)) d11 ∧
            Numeral E (chi [11, v, 10] (fEqE 2 0 1)) eq11v ∧
            (∃ ne i1, CalcNc E eq11v ne ∧ CalcIc E (n11 k) ne i1 ∧ CalcNc E i1 a1) ∧
            (∃ na1 i2, CalcNc E a1 na1 ∧ CalcIc E d11 na1 i2 ∧ CalcNc E i2 a2) ∧
            CalcNc E a2 n2 ∧ CalcUc E v11 n2 u2 ∧ CalcNc E u2 (isNum v k)) →
        (∀ w v : Nat, 12 ≤ w → 14 ≤ v → w ≠ v → ∀ k, NatObject E k →
          ∀ vw e0 u i r, Numeral E w vw → Numeral E (chi [10] (fEmpty 0)) e0 →
            CalcUc E vw (isNum v k) u → CalcIc E (isNum v k) u i → CalcIc E e0 i r → InternalProvC E r) →
        (∀ v : Nat, 14 ≤ v → ∀ k, NatObject E k →
          ∀ vv dv e0 na i1 a n2 u2 ex r,
            Numeral E v vv → Numeral E (chi [v, 10] (fDomE 1 0)) dv → Numeral E (chi [10] (fEmpty 0)) e0 →
            CalcNc E (isNum v k) na → CalcIc E dv na i1 → CalcNc E i1 a →
            CalcNc E a n2 → CalcUc E vv n2 u2 → CalcNc E u2 ex → CalcIc E e0 ex r → InternalProvC E r) →
        (∀ v w : Nat, 14 ≤ v → 14 ≤ w → v ≠ w → ∀ k, NatObject E k →
          ∀ dv dw e0 eqvw i1 i2 i3 i4 r,
            Numeral E (chi [v, 10] (fDomE 1 0)) dv → Numeral E (chi [w, 10] (fDomE 1 0)) dw →
            Numeral E (chi [10] (fEmpty 0)) e0 → Numeral E (chi [v, w, 10] (fEqE 2 0 1)) eqvw →
            CalcIc E e0 eqvw i1 → CalcIc E dw i1 i2 → CalcIc E dv i2 i3 →
            CalcIc E (isNum w k) i3 i4 → CalcIc E (isNum v k) i4 r → InternalProvC E r) →
        (∀ v : Nat, 14 ≤ v → ∀ z, PalomarZF207History.Empty E z →
          ∀ dv e0 fz i1 i2 r,
            Numeral E (chi [v, 10] (fDomE 1 0)) dv → Numeral E (chi [10] (fEmpty 0)) e0 →
            Numeral E (chi [v, 10] (J_trans 1 (fEmpty 0))) fz →
            CalcIc E e0 fz i1 → CalcIc E dv i1 i2 → CalcIc E (isNum v z) i2 r → InternalProvC E r) →
        (∀ u v : Nat, 14 ≤ u → 14 ≤ v → u ≠ v → ∀ k k', NatObject E k → Succ E k k' →
          ∀ du dv e0 suv i1 i2 i3 i4 r,
            Numeral E (chi [u, 10] (fDomE 1 0)) du → Numeral E (chi [v, 10] (fDomE 1 0)) dv →
            Numeral E (chi [10] (fEmpty 0)) e0 → Numeral E (chi [u, v, 10] (J_trans 2 (fSucc 0 1))) suv →
            CalcIc E e0 suv i1 → CalcIc E dv i1 i2 → CalcIc E du i2 i3 →
            CalcIc E (isNum v k') i3 i4 → CalcIc E (isNum u k) i4 r → InternalProvC E r) →
        ∀ x : V, NatObject E x → InternalProvC E x →
          ∀ d14 e0 cprov14 i1 i2 r,
            Numeral E (chi [14, 10] (fDomE 1 0)) d14 → Numeral E (chi [10] (fEmpty 0)) e0 →
            Numeral E (chi [14, 10] (J_trans 1 fA)) cprov14 →
            CalcIc E e0 cprov14 i1 → CalcIc E d14 i1 i2 → CalcIc E (isNum 14 x) i2 r → InternalProvC E r)
    (hprem : ∃ x : V, Numeral E n x ∧ InternalProvC E x) :
    ∃ y : V, Numeral E cOut y ∧ InternalProvC E y := by
  let S := hilbSysV V E hNE hM
  obtain ⟨n11, n12, isNum, fP, ps, hfPb, hn_nat, hfP_iff, hn11_std, his_def, his_vac, his_ex, his_uniq, his_zero, his_succ⟩ :=
    provC_isnum_system V E hNE hM
  obtain ⟨x, hx_num, hx_prov⟩ := hprem
  have hx_eq : x = (numV V E hNE hM n).val := numeral_eq_numV V E hNE hM hx_num
  rw [hx_eq] at hx_prov
  let E0 := C_emptyV V E hNE hM
  let D11 := D_lblV V E hNE hM 11
  let D14 := D_lblV V E hNE hM 14
  let Eq11_14 := Eq_lblV V E hNE hM 11 14
  let C_num11 := numV V E hNE hM (chi [11, 10] (J_trans 1 (fNum n 0)))
  let C_prov11 := numV V E hNE hM (chi [11, 10] (J_trans 1 fA))
  let C_prov14 := numV V E hNE hM (chi [14, 10] (J_trans 1 fA))
  have ⟨his14_nat, his14_spec⟩ := his_def 14 (by omega) (numV V E hNE hM n).val (numV V E hNE hM n).2
  let isNum14 : NatV V E := ⟨isNum 14 (numV V E hNE hM n).val, his14_nat⟩
  have hn11_eq : n11 (numV V E hNE hM n).val = C_num11.val := by
    have h := hn11_std n (numV V E hNE hM n).val (numV_spec V E hNE hM n)
    generalize hm : chi [11, 10] (J_trans 1 (fNum n 0)) = m at h
    have h' := numeral_eq_numV V E hNE hM h
    rw [← hm] at h'; exact h'
  have his14_eq : isNum14 = S.exC (numV V E hNE hM 11) (S.andC D11 (S.andC C_num11 Eq11_14)) := by
    obtain ⟨v11, d11, eq11, a1, a2, n2, u2, hv11, hd11, heq11, ⟨ne, i1, hne, hi1, ha1⟩, ⟨na1, i2, hna1, hi2, ha2⟩, hn2, hu2, hres⟩ := his14_spec
    have e1 : v11 = (numV V E hNE hM 11).val := numeral_eq_numV V E hNE hM hv11
    have e2 : d11 = D11.val := by
      generalize hm : chi [11, 10] (fDomE 1 0) = m at hd11
      have h' := numeral_eq_numV V E hNE hM hd11
      have hd : D_lbl 11 = m := hm
      dsimp only [D11, D_lblV]; rw [hd]; exact h'
    have e3 : eq11 = Eq11_14.val := by
      generalize hm : chi [11, 14, 10] (fEqE 2 0 1) = m at heq11
      have h' := numeral_eq_numV V E hNE hM heq11
      have he : Eq_lbl 11 14 = m := hm
      dsimp only [Eq11_14, Eq_lblV]; rw [he]; exact h'
    subst e1; subst e2; subst e3; rw [hn11_eq] at hi1
    have e4 := calcNc_uniq V E hNE hM hne (ncV_spec V E hNE hM Eq11_14); subst e4
    have e5 := calcIc_uniq V E hNE hM hi1 (icV_spec V E hNE hM C_num11 _); subst e5
    have e6 := calcNc_uniq V E hNE hM ha1 (ncV_spec V E hNE hM _); subst e6
    have e7 := calcNc_uniq V E hNE hM hna1 (ncV_spec V E hNE hM _); subst e7
    have e8 := calcIc_uniq V E hNE hM hi2 (icV_spec V E hNE hM D11 _); subst e8
    have e9 := calcNc_uniq V E hNE hM ha2 (ncV_spec V E hNE hM _); subst e9
    have e10 := calcNc_uniq V E hNE hM hn2 (ncV_spec V E hNE hM _); subst e10
    have e11 := calcUc_uniq V E hNE hM hu2 (ucV_spec V E hNE hM (numV V E hNE hM 11) _); subst e11
    exact Subtype.ext (calcNc_uniq V E hNE hM hres (ncV_spec V E hNE hM _))
  have hCp14_spec : Numeral E (chi [14, 10] (J_trans 1 fA)) C_prov14.val :=
    numV_spec V E hNE hM (chi [14, 10] (J_trans 1 fA))
  -- Step 1: Invoke hlift at x = numV n
  have hprov14 : S.ProvCtx [isNum14, D14, E0] C_prov14 := by
    have h := hlift n11 n12 isNum fP ps hfPb hn_nat hfP_iff
      his_def his_vac his_ex his_uniq his_zero his_succ (numV V E hNE hM n).val (numV V E hNE hM n).2 hx_prov
      D14.val E0.val C_prov14.val (icV V E hNE hM E0 C_prov14).val (icV V E hNE hM D14 (icV V E hNE hM E0 C_prov14)).val
      (icV V E hNE hM isNum14 (icV V E hNE hM D14 (icV V E hNE hM E0 C_prov14))).val
    generalize hm14 : chi [14, 10] (fDomE 1 0) = m14 at h
    generalize hm0 : chi [10] (fEmpty 0) = m0 at h
    have hd14 : D_lbl 14 = m14 := hm14
    have he0 : C_empty = m0 := hm0
    exact h (by dsimp only [D14, D_lblV]; rw [hd14]; exact numV_spec V E hNE hM m14)
      (by dsimp only [E0, C_emptyV]; rw [he0]; exact numV_spec V E hNE hM m0)
      hCp14_spec
      (icV_spec V E hNE hM E0 C_prov14) (icV_spec V E hNE hM D14 (icV V E hNE hM E0 C_prov14))
      (icV_spec V E hNE hM isNum14 (icV V E hNE hM D14 (icV V E hNE hM E0 C_prov14)))
  -- Step 2: Internal existence of a witness for isNum14
  have hex14 : S.ProvCtx [E0] (S.exC (numV V E hNE hM 14) (S.andC D14 isNum14)) := by
    have h := his_ex 14 (by omega) (numV V E hNE hM n).val (numV V E hNE hM n).2
      (numV V E hNE hM 14).val D14.val E0.val
      (ncV V E hNE hM isNum14).val
      (icV V E hNE hM D14 (ncV V E hNE hM isNum14)).val
      (S.andC D14 isNum14).val
      (ncV V E hNE hM (S.andC D14 isNum14)).val
      (ucV V E hNE hM (numV V E hNE hM 14) (ncV V E hNE hM (S.andC D14 isNum14))).val
      (S.exC (numV V E hNE hM 14) (S.andC D14 isNum14)).val
      (icV V E hNE hM E0 (S.exC (numV V E hNE hM 14) (S.andC D14 isNum14))).val
    generalize hm14 : chi [14, 10] (fDomE 1 0) = m14 at h
    generalize hm0 : chi [10] (fEmpty 0) = m0 at h
    have hd14 : D_lbl 14 = m14 := hm14
    have he0 : C_empty = m0 := hm0
    exact h (numV_spec V E hNE hM 14)
      (by dsimp only [D14, D_lblV]; rw [hd14]; exact numV_spec V E hNE hM m14)
      (by dsimp only [E0, C_emptyV]; rw [he0]; exact numV_spec V E hNE hM m0)
      (ncV_spec V E hNE hM isNum14) (icV_spec V E hNE hM D14 _) (ncV_spec V E hNE hM _)
      (ncV_spec V E hNE hM _) (ucV_spec V E hNE hM (numV V E hNE hM 14) _) (ncV_spec V E hNE hM _) (icV_spec V E hNE hM E0 _)
  -- Step 3: Congruence C_prov14 -> C_prov11 under Eq 11 14 via ZF validity
  have hswap : S.ProvCtx [Eq11_14, C_prov14, D11, D14, E0] C_prov11 :=
    zf_swap_1 V E hNE hM fA hfA1 11 14 (by omega) (by omega)
  -- Step 4: Transform isNum14 into ExC 11 (D11 ∧ (C_num11 ∧ C_prov11))
  let target := S.exC (numV V E hNE hM 11) (S.andC D11 (S.andC C_num11 C_prov11))
  have hvE11 : S.Vac (numV V E hNE hM 11) E0 :=
    vac_chi V E hNE hM [10] (fun u hu => by simp at hu; omega) (fEmpty 0) (bound_fEmpty 0 1 (by omega)) 11 (by omega) (by simp)
  have hvE14 : S.Vac (numV V E hNE hM 14) E0 :=
    vac_chi V E hNE hM [10] (fun u hu => by simp at hu; omega) (fEmpty 0) (bound_fEmpty 0 1 (by omega)) 14 (by omega) (by simp)
  have himp11 : S.ProvCtx ([C_prov14, D14] ++ [E0]) (S.ic isNum14 target) := by
    rw [his14_eq]
    refine S.ex_imp_under hvE11 (fun g hg => ?_) ?_
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at hg
      rcases hg with rfl | rfl
      · exact S.ctx_lift (vac_chi V E hNE hM [14, 10] (fun u hu => by simp at hu; omega) (J_trans 1 fA)
          (provC_num_code_bridge.2.2.2.1 fA 1 2 (bound_mono fA hfA1 (by omega)) (by omega)) 11 (by omega) (by simp))
      · exact S.ctx_lift (vac_chi V E hNE hM [14, 10] (fun u hu => by simp at hu; omega) (fDomE 1 0) (bound_fDomE 1 0 2 (by omega) (by omega)) 11 (by omega) (by simp))
    · have h0 : S.ProvCtx [S.andC D11 (S.andC C_num11 Eq11_14), C_prov14, D14, E0] (S.andC D11 (S.andC C_num11 Eq11_14)) := S.ctx_mem List.mem_cons_self
      have hD11 := S.ctx_andE1 h0
      have hCn := S.ctx_andE1 (S.ctx_andE2 h0)
      have hEq := S.ctx_andE2 (S.ctx_andE2 h0)
      have hCp14 : S.ProvCtx [S.andC D11 (S.andC C_num11 Eq11_14), C_prov14, D14, E0] C_prov14 := S.ctx_mem (List.mem_cons_of_mem _ List.mem_cons_self)
      have hD14 : S.ProvCtx [S.andC D11 (S.andC C_num11 Eq11_14), C_prov14, D14, E0] D14 := S.ctx_mem (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))
      have hE : S.ProvCtx [S.andC D11 (S.andC C_num11 Eq11_14), C_prov14, D14, E0] E0 := S.ctx_mem (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))
      have hCp11 : S.ProvCtx [S.andC D11 (S.andC C_num11 Eq11_14), C_prov14, D14, E0] C_prov11 :=
        S.ctx_cut_list hswap (fun d hd => by
          cases hd with | head => exact hEq | tail _ hd => cases hd with | head => exact hCp14 | tail _ hd =>
          cases hd with | head => exact hD11 | tail _ hd => cases hd with | head => exact hD14 | tail _ hd =>
          cases hd with | head => exact hE | tail _ hd => cases hd)
      exact S.ctx_andI hD11 (S.ctx_andI hCn hCp11)
  have hbody14 : S.ProvCtx [S.andC D14 isNum14, E0] target := by
    have h0 : S.ProvCtx [S.andC D14 isNum14, E0] (S.andC D14 isNum14) := S.ctx_mem List.mem_cons_self
    have hD14 := S.ctx_andE1 h0
    have his := S.ctx_andE2 h0
    have hE : S.ProvCtx [S.andC D14 isNum14, E0] E0 := S.ctx_mem (List.mem_cons_of_mem _ List.mem_cons_self)
    have hCp14 : S.ProvCtx [S.andC D14 isNum14, E0] C_prov14 :=
      S.ctx_cut_list hprov14 (fun d hd => by
        cases hd with | head => exact his | tail _ hd => cases hd with | head => exact hD14 | tail _ hd =>
        cases hd with | head => exact hE | tail _ hd => cases hd)
    have hI : S.ProvCtx [S.andC D14 isNum14, E0] (S.ic isNum14 target) :=
      S.ctx_cut_list himp11 (fun d hd => by
        cases hd with | head => exact hCp14 | tail _ hd => cases hd with | head => exact hD14 | tail _ hd =>
        cases hd with | head => exact hE | tail _ hd => cases hd)
    exact S.ctx_impE hI his
  -- Step 5: Eliminate ExC 14 and generalize over 10
  have hvT14 : S.VacUnder E0 (numV V E hNE hM 14) target :=
    S.vacUnder_ex hvE14 hvE11
      (S.vacUnder_and hvE14
        (S.ctx_lift (vac_chi V E hNE hM [11, 10] (fun u hu => by simp at hu; omega) (fDomE 1 0) (bound_fDomE 1 0 2 (by omega) (by omega)) 14 (by omega) (by simp)))
        (S.vacUnder_and hvE14
          (S.ctx_lift (vac_chi V E hNE hM [11, 10] (fun u hu => by simp at hu; omega) (J_trans 1 (fNum n 0))
            (provC_num_code_bridge.2.2.2.1 (fNum n 0) 1 2 (bound_fNum_local n 0 2 (by omega)) (by omega)) 14 (by omega) (by simp)))
          (S.ctx_lift (vac_chi V E hNE hM [11, 10] (fun u hu => by simp at hu; omega) (J_trans 1 fA)
            (provC_num_code_bridge.2.2.2.1 fA 1 2 (bound_mono fA hfA1 (by omega)) (by omega)) 14 (by omega) (by simp)))))
  have hres0 : S.ProvCtx [E0] target :=
    S.ex_elim_under (Γ := []) hvE14 (fun _ h => by cases h) hvT14 hex14 hbody14
  have hgen : S.prov (S.uc (numV V E hNE hM 10) (S.ic E0 target)) := S.gen (numV V E hNE hM 10) hres0
  have uc_ic_ex_and2 : ∀ v10 e0 v11 d11 cn cp : Nat,
      S.uc (numV V E hNE hM v10) (S.ic (numV V E hNE hM e0) (S.exC (numV V E hNE hM v11)
        (S.andC (numV V E hNE hM d11) (S.andC (numV V E hNE hM cn) (numV V E hNE hM cp))))) =
      numV V E hNE hM (Uc v10 (Ic e0 (ExC v11 (AndC d11 (AndC cn cp))))) := by
    intro v10 e0 v11 d11 cn cp
    rw [andCV_num, andCV_num, exCV_num]; dsimp only [S, hilbSysV]; rw [icV_num, ucV_num]
  have heq_code : S.uc (numV V E hNE hM 10) (S.ic E0 target) = numV V E hNE hM cOut := by
    rw [hcOut]; exact uc_ic_ex_and2 _ _ _ _ _ _
  rw [heq_code] at hgen
  exact ⟨(numV V E hNE hM cOut).val, numV_spec V E hNE hM cOut, hgen⟩

theorem main_proof (n : Nat)
    (hprem : ∃ x : V, Numeral E n x ∧ InternalProvC E x) :
    ∃ y : V, Numeral E
      (chi0 (kappa (.ex (.and (numForm n) fArithProvC1Var)))) y ∧
      InternalProvC E y :=
  main_proof_gen V E hNE hM n fArithProvC1Var provC_num_code_bridge.2.2.2.2.1
    (chi0 (kappa (.ex (.and (numForm n) fArithProvC1Var))))
    (provC_num_code_bridge.1 n)
    (provC_sigma1_deriv_lift V E hNE hM)
    hprem

end ReduceCtx

end SolSigma1Reduce

theorem solution :
    ∀ (V : Type) (E : V → V → Prop), Nonempty V → Model E → ∀ n : Nat,
      (∃ x : V, PalomarZF207History.Numeral E n x ∧ PalomarZF207ChiGate.InternalProvC E x) →
      (∃ y : V, PalomarZF207History.Numeral E
        (PalomarZF207ChiGate.chi0 (PalomarZF207ChiGate.kappa
          (.ex (.and (PalomarZF207ChiGate.numForm n) PalomarZF207ChiGate.fArithProvC1Var)))) y ∧
        PalomarZF207ChiGate.InternalProvC E y) :=
  SolSigma1Reduce.main_proof
