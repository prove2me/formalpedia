-- Prove2me | solution 1 for GlobalTheory.RowIndex.exists_frames
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-05T23:51:48.127481+00:00
-- url     : https://prove2.me/submissions/8e2ee0ca-c34b-4c73-9c3b-09fb1dc0980d

import Mathlib
import Definitions.hex_6c.hex_a0.Def_Formalism_SharpRestriction_CuspSpanNormBounds_GlobAut
import Definitions.hex_8f.hex_6e.Def_Formalism_SharpRestriction_GlobalSchurBounds_GeneralLinearActions_GapAtLeast
import Definitions.hex_af.hex_78.Def_Formalism_LocalRingCardinality_RhoDetPrimeEqMuTildeMulChiPow
import Definitions.hex_66.hex_eb.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_ExistsReduction
import Definitions.hex_6d.hex_6f.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_UnramifiedDegreeOneOfNcardPlacesOver
import Definitions.hex_ef.hex_06.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_ExistsReductionActionChosenPlaces
import Definitions.hex_35.hex_fa.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_VolRatioProd
import Definitions.hex_85.hex_5f.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_ExistsChoiceOfIdem
import Definitions.hex_c6.hex_da.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_VolRatioRows
import Theorems.hex_d3.hex_f8.Thm_GlobalTheory_RowIndex_conj_reduction
import Theorems.hex_db.hex_ef.Thm_GlobalTheory_RowIndex_entry_eq
import Theorems.hex_8d.hex_07.Thm_GlobalTheory_RowIndex_exists_frame_of_dual
import Theorems.hex_8f.hex_51.Thm_GlobalTheory_RowIndex_hI_latEnd
import Theorems.hex_01.hex_92.Thm_GlobalTheory_RowIndex_sigI_hI
import Theorems.hex_31.hex_ea.Thm_GlobalTheory_RowLev_Inhab_exists_reduction
import Theorems.hex_a2.hex_50.Thm_GlobalTheory_RowLev_Inhab_ker_eq_extId
import Theorems.hex_79.hex_a0.Thm_GlobalTheory_RowLev_PlFrame_ActsAs_mul
import Theorems.hex_6d.hex_32.Thm_GlobalTheory_RowLev_PlFrame_actsAs_one
import Theorems.hex_30.hex_59.Thm_GlobalTheory_RowLev_PlFrame_exists_actsAs
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
set_option autoImplicit false

section
noncomputable section
namespace GlobalTheory.RowLev
open Formalism.MainNotions.S MeasureTheory NumberField IsDedekindDomain Matrix
open Formalism.UG Formalism.UG.P
open scoped TensorProduct
namespace Inhab
end Inhab
end GlobalTheory.RowLev
end
end
section
noncomputable section
namespace GlobalTheory.RowLev
open Formalism.MainNotions.S MeasureTheory NumberField IsDedekindDomain Matrix
open Formalism.UG Formalism.UG.P
open scoped TensorProduct
open Inhab
namespace PlFrame
variable {I : AutInst} {N p : ℕ} {w : HeightOneSpectrum (𝓞 I.E)} (fr : PlFrame I N p w)
end PlFrame
end GlobalTheory.RowLev
end
end
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.MainNotions.S GlobalTheory.RowLev GlobalTheory.RowLev.Inhab NumberField IsDedekindDomain Matrix Formalism.UG MeasureTheory
open scoped TensorProduct Classical
noncomputable section
open GlobalTheory GlobalTheory.RowIndex
variable {I : AutInst}
theorem solution {N p : ℕ} {w w' : HeightOneSpectrum (𝓞 I.E)} (hn : I.n = N) (hp : p.Prime)
    (hw : Ideal.absNorm w.asIdeal = p) (hw' : Ideal.absNorm w'.asIdeal = p) (hc : IsConj I w w')
    (b b' : Fin N → I.Lf) (hb : ∀ i j, hI (b' i) (b j) - (if i = j then 1 else 0) ∈ extId I w.asIdeal) :
    ∃ (fr : PlFrame I N p w) (fr' : PlFrame I N p w'), (∀ j, fr.c (b j) = Pi.single j 1) ∧
      (∀ j, fr'.c (b' j) = Pi.single j 1) ∧ (∀ a, fr'.r a = fr.r (sigI I a)) ∧
      ∀ (x : I.Gf) (hx : x ∈ I.Kset) (M : GL (Fin N) (ZMod p)), fr.ActsAs x M →
        ∀ i j, fr.c (latEnd hx (b j)) i = M.1 i j ∧ fr'.c (latEnd hx (b' j)) i = (M⁻¹).1 j i := by
  obtain ⟨r, hr⟩ := exists_reduction (F := I.F) (E := I.E) p hp w hw
  have hker := ker_eq_extId hp.ne_zero r hr
  have hdual : ∀ i j, r (hI (b' i) (b j)) = if i = j then 1 else 0 := by
    intro i j
    have h := hb i j
    rw [← hker, RingHom.mem_ker, map_sub, sub_eq_zero] at h
    rw [h]
    split_ifs <;> simp
  obtain ⟨fr, hfr, hfc⟩ := exists_frame_of_dual hn hp hw r hr b b' hdual
  have hr' := conj_reduction hc r hr
  have hdual' : ∀ i j, (r.comp (sigI I)) (hI (b i) (b' j)) = if i = j then 1 else 0 := by
    intro i j
    rw [RingHom.comp_apply, sigI_hI, hdual j i]
    by_cases e : i = j
    · subst e; simp
    · simp [e, Ne.symm e]
  obtain ⟨fr', hfr', hfc'⟩ := exists_frame_of_dual hn hp hw' (r.comp (sigI I)) hr' b' b hdual'
  have hb1 : ∀ j, fr.c (b j) = Pi.single j 1 := by
    intro j
    funext i
    rw [hfc, hdual]
    simp [Pi.single_apply]
  refine ⟨fr, fr', hb1, fun j => ?_, fun a => ?_, ?_⟩
  · funext i
    rw [hfc', hdual']
    simp [Pi.single_apply]
  · rw [hfr', hfr]
    rfl
  · intro x hx M hM i j
    refine ⟨(entry_eq fr b hb1 hx hM i j).symm, ?_⟩
    have hxi : x⁻¹ ∈ I.Kset := (Ksub I).inv_mem hx
    obtain ⟨M2, hM2⟩ := fr.exists_actsAs hxi
    have hmul : fr.ActsAs (x * x⁻¹) (M.1 * M2) := PlFrame.ActsAs.mul fr hxi hM hM2
    rw [mul_inv_cancel] at hmul
    have h1 : M.1 * M2 = 1 := PlFrame.ActsAs.unique fr (Ksub I).one_mem hmul fr.actsAs_one
    have h2 : (M⁻¹).1 = M2 := by
      calc (M⁻¹).1 = (M⁻¹).1 * (M.1 * M2) := by rw [h1, mul_one]
        _ = M2 := by rw [← mul_assoc, Units.inv_mul, one_mul]
    have e2 := entry_eq fr b hb1 hxi hM2 j i
    rw [hfc', RingHom.comp_apply, sigI_hI, hI_latEnd, ← hfc, ← e2, h2]
