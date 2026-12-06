-- Prove2me | solution 1 for ssc_ham_color_test
-- status  : ACCEPTED   (prove)
-- author  : @Soh Kumabe
-- created : 2026-12-05T04:56:09.354971+00:00
-- url     : https://prove2.me/submissions/28256732-48b5-4e59-8eca-8169ae00f62b

import Definitions.hex_31.hex_0d.Def_SscHamDecision
import Theorems.hex_78.hex_89.Thm_ssc_ham_connectivity_test
open Ssc Ssc.HamCuts

private theorem validOK {m n : ℕ} (src dst : Fin m → Fin n) (G T : Finset (Fin m)) :
    validBits src dst G T=true ↔ Valid src dst G T := by simp [validBits,Valid,Finset.card_image_iff]

theorem solution {m n : ℕ} (src dst : Fin m → Fin n) (G S : Finset (Fin m))
    (v : Valid src dst G S) (a : terminals src dst S) (c : terminals src dst S → terminals src dst S) :
    testColor src dst G S a c=true ↔ boundaryTest src dst G S a c := by
  let U := terminals src dst S
  let bitRay := fun (T : Finset (Fin m)) (x y : U) => decide ((∃ i∈T, src i=x.val ∧ dst i=y.val) ∨ c x=c y)
  have con (T) : connectTest (bitRay T) a=true ↔ Connected a (joined (localArcs src dst U T) (fun x y=>c x=c y)) := by
    have eq : (fun x y=>bitRay T x y=true)=joined (localArcs src dst U T) (fun x y=>c x=c y) := by
      funext x y
      apply propext
      change decide ((∃ i∈T, src i=x.val ∧ dst i=y.val) ∨ c x=c y) = true ↔ _
      exact decide_eq_true_iff
    rw [ssc_ham_connectivity_test,eq]
  change (connectTest (bitRay S) a && decide _) = true ↔ _
  simp only [Bool.and_eq_true,decide_eq_true_eq]
  constructor
  · rintro ⟨cs,minimal⟩
    refine ⟨(con _).mp cs,?_⟩
    intro T tv tails heads tc
    have same : T.card=S.card := by
      calc
        T.card=(T.image src).card := (Finset.card_image_of_injOn tv.2.1).symm
        _=(S.image src).card := congrArg Finset.card tails
        _=S.card := Finset.card_image_of_injOn v.2.1
    exact minimal T (Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _,same⟩) ((validOK ..).mpr tv)
      tails heads ((con T).mpr tc)
  · rintro ⟨cs,minimal⟩
    refine ⟨(con _).mpr cs,?_⟩
    intro T _ tv tails heads tc
    exact minimal T ((validOK ..).mp tv) tails heads ((con T).mp tc)
