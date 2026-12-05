-- Prove2me | solution 1 for PositivityTheory.RgHe.Dec.flip_decomposition_holds
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-05T15:07:55.188741+00:00
-- url     : https://prove2.me/submissions/d4b3c90c-3ee6-4a41-95b0-6e977df3efcb

import Definitions.hex_62.hex_9d.Def_Development_WeilBound_RepresentationTheoryGL_HolomorphicDiscreteSeries_FlipDecomposition_FlipDecAlt
import Definitions.hex_33.hex_ca.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_FlipUSymmCont
import Definitions.hex_50.hex_ac.Def_Development_WeilBound_RepresentationTheoryGL_HolomorphicDiscreteSeries_FlipDecomposition_FlipDec
import Theorems.hex_d6.hex_0d.Thm_PositivityTheory_RgHe_Dec_casT_flip
import Theorems.hex_92.hex_af.Thm_PositivityTheory_RgHe_Dec_flip_he
import Theorems.hex_3e.hex_d8.Thm_PositivityTheory_RgHe_Dec_formT_flip
import Theorems.hex_2f.hex_43.Thm_PositivityTheory_RgHe_Dec_isDS_of_flip
import Theorems.hex_6b.hex_85.Thm_PositivityTheory_RgHe_Dec_mem_SmT_flip
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Matrix Finset
open scoped InnerProductSpace
open PositivityTheory PositivityTheory.RgHe PositivityTheory.RgHe.Dec
open Formalism.REAL Formalism.MainNotions.S PositivityTheory.UnitaryDecomposition
theorem solution : FlipDec := by
  intro m ε lam H _ _ π X hF
  let Y : Dec ε lam π :=
    { S := X.S
      Hs := X.Hs
      nH := X.nH
      iH := X.iH
      cH := X.cH
      πs := X.πs
      ds := fun s hs => ⟨(X.ds s hs).1, isDS_of_flip (X.ds s hs).2⟩
      p := X.p
      pr := X.pr
      c := fun s => -X.c s
      κ := X.κ
      p_sm := fun s hs x hx => (mem_SmT_flip ε π _).1 (X.p_sm s hs x ((mem_SmT_flip ε π x).2 hx))
      sum := fun x hx => X.sum x ((mem_SmT_flip ε π x).2 hx)
      p_act := fun s hs g x hx =>
        X.p_act s hs ((GlobalTheory.CompanionTheory.NegDS.flipU (flip_he ε)).symm g) x ((mem_SmT_flip ε π x).2 hx)
      pr_act := fun s hs g x hx =>
        X.pr_act s hs ((GlobalTheory.CompanionTheory.NegDS.flipU (flip_he ε)).symm g) x ((mem_SmT_flip ε π x).2 hx)
      form := fun s hs x hx y hy => by
        have h := X.form s hs x ((mem_SmT_flip ε π x).2 hx) y ((mem_SmT_flip ε π y).2 hy)
        rw [formT_flip] at h
        rw [neg_mul, ← h, neg_neg]
      cas := fun s hs x hx => by
        have h := X.cas s hs x ((mem_SmT_flip ε π x).2 hx)
        rwa [casT_flip] at h
      κ_inj := X.κ_inj }
  exact ⟨Y, hF⟩
