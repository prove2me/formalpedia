-- Prove2me | solution 1 for CapacityPositivity.results
-- status  : ACCEPTED   (prove)
-- author  : @JWang226
-- created : 2026-12-13T16:44:16.459912+00:00
-- url     : https://prove2.me/submissions/f758f864-095e-4a63-b77a-88d5bfb2b14a

import Definitions.hex_f0.hex_9a.Def_QPCWitness
import Definitions.hex_5c.hex_fb.Def_QPCRecovery
import Definitions.hex_05.hex_e2.Def_QPCSigned
import Theorems.hex_77.hex_55.Thm_CapacityPositivity_GameEncoding_Table_table_promise

/-!
# Reducing all three conclusions to the game comparison

The only input from channel analysis here is a computable construction
of two classical-input channels. A finite witness must yield a strategy
at most as large as its memory. The cutoff used by the finite game test
is computed from the final channel description.
-/

namespace CapacityPositivity
open Noncomputability Noncomputability.Channel
open Nat.Partrec (Code)
open GameEncoding

def GameComparison : Prop :=
  ∃ (p : Table → Pair) (x y : Table → MatrixCode), Computable x ∧ Computable y ∧
    ∀ t, (p t).ClassicalInput ∧ Encodes (x t) (p t).first ∧ Encodes (y t) (p t).second ∧
      (t.High → (p t).Violated) ∧ ∀ b, (p t).Witness b → t.Good b

private theorem computable_bound {α : Type} [Primcodable α] (p : α → Pair)
    (x : α → MatrixCode) (hx : Computable x) (he : ∀ a, Encodes (x a) (p a).first)
    (f : α → ℕ) (hf : Computable f) : Computable fun a => (p a).bound (f a) := by
  have hi : Computable (fun a => (p a).input) :=
    (Computable.fst.comp hx).of_eq fun a => (he a).dims.1
  have ho : Computable (fun a => (p a).output) :=
    (Computable.fst.comp (Computable.snd.comp hx)).of_eq fun a => (he a).dims.2
  have mul := Primrec.nat_mul.to_comp
  have sz := mul.comp (mul.comp hi ho) (Computable.const 4)
  have base := mul.comp (Computable.const 2) (mul.comp (Computable.const 2) sz)
  exact mul.comp (Computable.const 2) (Binary.pow_rec.to_comp.comp base
    (mul.comp (Computable.const 2) (Primrec.succ.to_comp.comp hf)))

theorem delay_of_comparison (games : ∃ T, Table.Promise T) (h : GameComparison) :
    DelayStatement := by
  obtain ⟨G, hG, spec⟩ := games
  obtain ⟨p,x,y,hx,hy,build⟩ := h
  intro ℓ hℓ ε hε
  obtain ⟨g,hg,hout⟩ := lift_family p x y hx hy
    (fun t => ⟨(build t).1,(build t).2.1,(build t).2.2.1⟩) ε hε
  have hb := computable_bound p x hx (fun t => (build t).2.1) (ℓ ∘ g) (hℓ.1.comp hg)
  obtain ⟨test,ht,hs,ha⟩ := Table.bounded_test G _ hG (hb.comp hG) (fun c => (spec c).2)
  suffices red : JointReduction 0 (plateau ℓ 0 ε) from ⟨red, joint_undecidable red⟩
  apply delay_of_test ℓ ε (g ∘ G) (hg.comp hG) test ht hs
  intro c
  obtain ⟨T, hT, cap, pos, zero, early⟩ := hout (G c)
  have high := (build (G c)).2.2.2.1
  have witness := (build (G c)).2.2.2.2
  refine ⟨T,hT,cap,fun hc => (pos (high ((spec c).1 hc))).1,?_,?_⟩
  · intro hc
    suffices hn : ¬(p (G c)).Violated from (zero hn).1
    rintro ⟨b,hb'⟩
    obtain ⟨d,_,S,hS⟩ := witness b hb'
    exact absurd (hS.trans ((spec c).2 hc d S)) (by norm_num)
  · intro n hn hp
    obtain ⟨d,hd,S,hS⟩ := witness _ (early n hp)
    apply ha c
    refine ⟨d,hd.trans ?_,S,hS⟩
    have hbase : 0 < 2 * (2 * ((p (G c)).input * (p (G c)).output * 4)) := by
      have hi := (p (G c)).input_pos
      have ho := (p (G c)).output_pos
      positivity
    exact Nat.mul_le_mul_left 2 (Nat.pow_le_pow_right hbase
      (Nat.mul_le_mul_left 2 (Nat.le_succ_of_le hn)))

theorem results_of_comparison (games : ∃ T, Table.Promise T) (h : GameComparison) :
    PositivityStatement ∧ DelayStatement ∧ ThresholdStatement := by
  have d := delay_of_comparison games h
  exact ⟨positivity_of_delay d, d, threshold_of_delay d⟩

end CapacityPositivity

/-!
# From a finite synchronous game to a pair of rational channels

The code maps are primitive recursive. The proof constructs their
physical channels by public flags. Positive comparison advantage in
a given memory gives a strategy within that dimension. A high tracial
value supplies a pair of inputs with a positive integrated advantage.
-/

namespace CapacityPositivity

open Noncomputability GameEncoding

namespace Readout

def input (t : Table) : Signed.Input :=
  let a := t.questions * t.answers
  let e := Words.compile t
  (a+2,width a e,batch a e)

theorem input_rec : Primrec input := by
  have ha := Primrec.nat_mul.comp Words.questions_rec Words.answers_rec
  open Primrec in
  exact (nat_add.comp ha (const 2)).pair
    ((width_rec.comp ha Words.compile_rec).pair (batch_rec.comp ha Words.compile_rec))

def channelCode (side : Bool) (t : Table) := Signed.code side (input t)

theorem channelCode_rec (side : Bool) : Primrec (channelCode side) :=
  (Signed.code_rec side).comp input_rec

set_option maxHeartbeats 800000 in
theorem pair_exists (t : Table) :
    ∃ p : Pair, p.ClassicalInput ∧ Encodes (channelCode true t) p.first ∧
      Encodes (channelCode false t) p.second ∧ (t.High → p.Violated) ∧
      ∀ b, p.Witness b → t.Good b := by
  let a := t.questions * t.answers
  let e := Words.compile t
  let b := batch a e
  have hd : 0 < a+2 := by omega
  have ho := width_pos a e
  obtain ⟨S,hS,hR,he⟩ := combined_realized a e
  have hcode := Signed.encodes_pair hd ho b S hR
  refine ⟨Signed.pair hd ho b S, Signed.classicalInput hd ho b S, hcode.1, hcode.2, ?_, ?_⟩
  · intro ht
    obtain ⟨d,_,ρ,σ,C,g,hc,hρ,hσ,hg,hint,hg'⟩ := high t ht
    have reg : Regular ρ σ C := ⟨⟨1,1,hc⟩,hρ,hσ⟩
    apply Signed.violated_of_lower hd ho b S hS ρ σ hρ hσ g hg.continuousOn hint
    intro s hs
    obtain ⟨hr,hg''⟩ := hg' s hs
    have hl := (abs_le.mp (combined_exact e ρ σ C reg hs hr)).1
    rw [show Signed.value ho b S ρ σ s = _ from he d ρ σ s]
    refine hg''.trans ?_
    unfold target
    exact sub_le_iff_le_add.mpr (by linarith only [hl])
  · intro k hw
    obtain ⟨d,hd',ρ,σ,hρ,hσ,s,hs,hpos⟩ := Signed.point_of_witness hd ho b S hS hw
    obtain ⟨C,U,V,hc⟩ := Coordinates.exists_representation ρ σ hρ hσ
    have reg : Regular ρ σ C := ⟨⟨U,V,hc⟩,⟨plus a,Preparation.block_pd ρ hρ _⟩,
      ⟨plus a,Preparation.block_pd σ hσ _⟩⟩
    have hu := combined_upper e ρ σ C reg hs
    rw [show Signed.value ho b S ρ σ s = _ from he d ρ σ s] at hpos
    refine ⟨d,hd',?_⟩
    by_contra! bad
    exact hpos.not_ge (hu.trans (low t C hs (fun S => (bad S).le)))

end Readout

theorem game_comparison : GameComparison := by
  choose p hp using Readout.pair_exists
  exact ⟨p, Readout.channelCode true, Readout.channelCode false,
    (Readout.channelCode_rec true).to_comp, (Readout.channelCode_rec false).to_comp, hp⟩

theorem results_of_games (games : ∃ T, Table.Promise T) :
    PositivityStatement ∧ DelayStatement ∧ ThresholdStatement :=
  results_of_comparison games game_comparison

end CapacityPositivity

open CapacityPositivity

theorem solution : PositivityStatement ∧ DelayStatement ∧ ThresholdStatement :=
  results_of_games GameEncoding.Table.table_promise
