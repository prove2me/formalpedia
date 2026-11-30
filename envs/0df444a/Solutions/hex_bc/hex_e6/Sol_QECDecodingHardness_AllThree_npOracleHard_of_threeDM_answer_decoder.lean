-- Prove2me | solution 1 for QECDecodingHardness.AllThree.npOracleHard_of_threeDM_answer_decoder
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-27T15:16:56.736382+00:00
-- url     : https://prove2.me/submissions/7d0861b9-5f22-4970-896a-c64218266f4d

import Definitions.hex_66.hex_a2.Def_QECDecodingHardness_AllThree_search_hardness
import Theorems.hex_6d.hex_e0.Thm_PricingWithTips_threeDM_np_hard
import Theorems.hex_5b.hex_3f.Thm_Turing_TM2ComputableInPolyTime_comp_of_polytime
import Theorems.hex_d3.hex_6c.Thm_Turing_SubsequentialTransducer_tm2_polytime

namespace QECDecodingHardness.AllThree

open PricingWithTips

/-- transducer state: `false` before the delimiter, `true` after. -/
def projStep {Γ : Type} : Bool → Option (Γ ⊕ Bool) → Bool × List Bool
  | false, none => (true, [])
  | false, some _ => (false, [])
  | true, some (Sum.inr b) => (true, [b])
  | true, _ => (true, [])

theorem projRun_after {Γ : Type} (a : List Bool) :
    Turing.SubsequentialTransducer.run (projStep (Γ := Γ)) (fun _ => []) true
      (a.map (fun b => some (Sum.inr b))) = a := by
  induction a with
  | nil => rfl
  | cons b a ih =>
    simp only [List.map_cons, Turing.SubsequentialTransducer.run, projStep]
    rw [ih]; rfl

theorem projRun {Γ : Type} (x : List Γ) (a : List Bool) :
    Turing.SubsequentialTransducer.run (projStep (Γ := Γ)) (fun _ => []) false
      (oraclePairEncoding (x, a)) = a := by
  unfold oraclePairEncoding
  induction x with
  | nil =>
    simp only [List.map_nil, List.nil_append, List.cons_append,
      Turing.SubsequentialTransducer.run, projStep]
    exact projRun_after a
  | cons c x ih =>
    simp only [List.map_cons, List.cons_append, Turing.SubsequentialTransducer.run, projStep]
    simpa using ih

noncomputable def projMachine {Γ : Type} [Fintype Γ] :
    Turing.TM2ComputableInPolyTime (oraclePairEncoding (Γ := Γ)) (id : List Bool → List Bool)
      (Prod.snd : List Γ × List Bool → List Bool) := by
  let M := Classical.choice (Turing.SubsequentialTransducer.tm2_polytime
    (A := Option (Γ ⊕ Bool)) (B := Bool) (S := Bool) projStep (fun _ => []) false)
  exact
    { tm := M.tm
      inputAlphabet := M.inputAlphabet
      outputAlphabet := M.outputAlphabet
      time := M.time
      outputsFun := fun p => by
        have h := M.outputsFun (oraclePairEncoding p)
        simp only [id] at h
        rw [projRun] at h
        exact h }

end QECDecodingHardness.AllThree

open QECDecodingHardness.AllThree PricingWithTips

theorem solution (T : EncodedSearchTask)
    (htot : ∀ q : T.Query, ∃ a, T.accepts q a)
    (g : ThreeDMInstance → T.Query)
    (hg : Nonempty (Turing.TM2ComputableInPolyTime encodeThreeDMInstance T.encode g))
    (D : List Bool → Bool)
    (hD : Nonempty (Turing.TM2ComputableInPolyTime (id : List Bool → List Bool)
      (fun b : Bool => [b]) D))
    (hcorr : ∀ (I : ThreeDMInstance) (a : List Bool), T.accepts (g I) a →
      (D a = true ↔ ThreeDMYes I)) :
    NPOracleHard T := by
  refine ⟨htot, fun Γ L hL => ?_⟩
  have hfin : Finite Γ := by
    obtain ⟨V, p, ⟨M⟩, -⟩ := hL
    have : Fintype (M.tm.Γ M.tm.k₀) := M.tm.Γk₀Fin
    have hO : Finite (Option Γ) := Finite.of_equiv _ M.inputAlphabet
    exact Finite.of_injective (fun c : Γ => (some c : Option Γ)) (Option.some_injective _)
  have : Fintype Γ := Fintype.ofFinite Γ
  obtain ⟨f, ⟨hf⟩, hiff⟩ := threeDM_np_hard Γ L hL
  obtain ⟨hg⟩ := hg
  obtain ⟨hD⟩ := hD
  refine ⟨g ∘ f, fun p => D p.2, Turing.TM2ComputableInPolyTime.comp_of_polytime hf hg,
    Turing.TM2ComputableInPolyTime.comp_of_polytime projMachine hD, ?_⟩
  intro x a ha
  exact (hcorr (f x) a ha).trans (hiff x).symm

