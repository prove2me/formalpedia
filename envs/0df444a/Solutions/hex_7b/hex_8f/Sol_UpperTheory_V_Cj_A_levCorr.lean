-- Prove2me | solution 1 for UpperTheory.V.Cj.A.levCorr
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-19T00:48:25.899812+00:00
-- url     : https://prove2.me/submissions/f22ea131-c9f4-4704-bc50-862358c4d072

import Definitions.hex_99.hex_fa.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_ConjugateRepresentations_PartitionSolutions_SplitFacts
import Definitions.hex_b1.hex_58.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_LiteratureResults_DeRhamInj
import Definitions.hex_f7.hex_cf.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_ConjugateRepresentations_PartitionSolutions_LevCorr
import Theorems.hex_95.hex_d0.Thm_Formalism_CyclotomicNorms_Sqf_geo
import Theorems.hex_5c.hex_7b.Thm_UpperTheory_V_Lit_Dr_centralOf
import Theorems.hex_ec.hex_c8.Thm_UpperTheory_V_Lit_Dr_corrBasic
import Theorems.hex_fe.hex_a4.Thm_UpperTheory_V_Lit_Dr_corrBwd
import Theorems.hex_aa.hex_fb.Thm_UpperTheory_V_Lit_Dr_corrCochain
import Theorems.hex_da.hex_e8.Thm_UpperTheory_V_Lit_Dr_corrD
import Theorems.hex_37.hex_16.Thm_UpperTheory_V_Lit_Dr_corrFwd
import Theorems.hex_43.hex_d9.Thm_UpperTheory_V_Lit_Dr_corrInv
import Theorems.hex_72.hex_70.Thm_UpperTheory_V_Lit_Dr_corrSmooth
import Theorems.hex_6f.hex_73.Thm_UpperTheory_V_Lit_Dr_corrUniq
import Theorems.hex_de.hex_35.Thm_UpperTheory_V_Lit_Dr_corr_zero
import Theorems.hex_4d.hex_45.Thm_UpperTheory_V_Lit_Dr_levelVal

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
section
open UpperTheory.V.Cj.A
open NumberField Matrix GlobalTheory.CuspRep GlobalTheory.GKCoh UpperTheory.V.Af UpperTheory.V.Lit UpperTheory.V.Lit.Dr UpperTheory.V.Lit.Geo
private theorem dCo_zero' {E : Type} [Field E] [NumberField E] [IsTotallyComplex E] {a : ℕ} (ho : IsOpen (cone E a))
    (U : Subgroup (GL (Fin a) (Af E))) (Ξ : AlgRep E a) (q : ℕ) (α : Co Ξ q) (w : (geo ho U Ξ).Om q)
    (hw : Corr U Ξ α w.1) (hd : (geo ho U Ξ).dOm q w = 0) : dCo (smLie Ξ) α = 0 := by
  have h := corrD E a ho U Ξ q _ _ hw
  rw [hd] at h
  exact (corrUniq E a ho U Ξ (q + 1)).1 _ 0 _ h (corr_zero U Ξ)
end

set_option autoImplicit false
open UpperTheory.V.Cj.A
open NumberField Matrix GlobalTheory.CuspRep GlobalTheory.GKCoh UpperTheory.V.Af UpperTheory.V.Lit UpperTheory.V.Lit.Dr UpperTheory.V.Lit.Geo
namespace UpperTheory.V.Cj.A
theorem _root_.solution :
    LevCorr := by
  intro E _ _ _ a ho U Ξ q
  refine ⟨fun α hα hd => ?_, fun w hi hd hb => ?_⟩
  · have hv : ∀ X, LeftInv (α X) ∧ RightInv U (α X) := fun X => (levelVal E a U Ξ _).1 (hα.val X)
    obtain ⟨w, hw, h0⟩ := corrFwd E a U Ξ q α hα.equiv fun X => (hv X).2
    let w' : (geo ho U Ξ).Om q := ⟨w, fun s => ⟨corrSmooth E a U Ξ q _ w hw s, h0 s⟩⟩
    have hw' : Corr U Ξ α w'.1 := hw
    refine ⟨w', hw', (corrInv E a ho U Ξ q _ _ hw').1 fun X => (hv X).1, ?_⟩
    have h := corrD E a ho U Ξ q _ _ hw'
    rw [hd] at h
    exact (corrUniq E a ho U Ξ (q + 1)).2 0 _ 0 h (corr_zero U Ξ)
  · obtain ⟨η, hη⟩ := corrBwd E a ho U Ξ q w
    have e : dCo (smLie Ξ) η = 0 := dCo_zero' ho U Ξ q η w hη hd
    have b := (corrBasic E a U Ξ _ _ _ hη).2 hb
    obtain ⟨c1, c2⟩ := corrCochain E a U Ξ q _ _ hη
    exact ⟨η, hη, ⟨c1, b, fun X => (levelVal E a U Ξ _).2 ((corrInv E a ho U Ξ q _ _ hη).2 hi X) (c2 X)
      (centralOf E a _ (smLie Ξ) q η b (fun Y i _ => by rw [e]; rfl) X)⟩, e⟩
end UpperTheory.V.Cj.A
