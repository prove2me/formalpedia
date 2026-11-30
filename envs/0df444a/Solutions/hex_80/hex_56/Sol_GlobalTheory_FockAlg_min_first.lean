-- Prove2me | solution 1 for GlobalTheory.FockAlg.min_first
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-29T11:52:07.045974+00:00
-- url     : https://prove2.me/submissions/cac17590-81a9-4b8a-97a9-4ba2a1ab6137

import Mathlib
import Definitions.hex_55.hex_7e.Def_Formalism_SharpRestriction_Divisibility_SchurIrreducible
import Definitions.hex_14.hex_86.Def_Development_AbelianVarietyTheory_Definitions_Foundations_IsFockIPOfFockData
import Definitions.hex_4a.hex_6e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_WeightDegreeLeOfHomogeneousFockWeightVector
import Definitions.hex_00.hex_54.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FockHarmonicHomogeneousOfKType
import Definitions.hex_06.hex_9d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FischerDecompositionFockNoncompactParts
import Definitions.hex_57.hex_4a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FockHarmonicsGradedCompactStableStatement
import Definitions.hex_b8.hex_43.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_GlBlockFiniteDimModuleStructureStatement
import Definitions.hex_fb.hex_0d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FockOperatorsLieRepresentationCommuteStatement
import Definitions.hex_43.hex_86.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_OmEFormAndDegree
import Definitions.hex_49.hex_46.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FockPolynomialsLocallyFiniteRationalWeights
import Definitions.hex_d2.hex_f4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MinFirst
import Theorems.hex_f9.hex_06.Thm_GlobalTheory_FockAlg_MinFirst_hw_map
import Theorems.hex_00.hex_02.Thm_GlobalTheory_FockAlg_MinFirst_kStable_inf
import Theorems.hex_05.hex_18.Thm_GlobalTheory_FockAlg_MinFirst_kStable_sup
import Theorems.hex_f6.hex_68.Thm_GlobalTheory_FockAlg_MinFirst_exists_hw_notMem
import Theorems.hex_7c.hex_dc.Thm_GlobalTheory_FockAlg_MinFirst_hw_lift
import Theorems.hex_9d.hex_80.Thm_GlobalTheory_FockAlg_MinFirst_kLie1
import Theorems.hex_a8.hex_20.Thm_GlobalTheory_FockAlg_MinFirst_kLie2
import Theorems.hex_c9.hex_9a.Thm_GlobalTheory_FockAlg_MinFirst_wts1
import Theorems.hex_a3.hex_28.Thm_GlobalTheory_FockAlg_MinFirst_wts2
import Theorems.hex_f9.hex_09.Thm_GlobalTheory_FockAlg_MinFirst_fockAct1_fockAct2_commute
import Theorems.hex_c3.hex_56.Thm_GlobalTheory_FockAlg_MinFirst_ofType_of_hw
import Theorems.hex_07.hex_88.Thm_GlobalTheory_FockAlg_MinFirst_exists_contr
import Theorems.hex_c7.hex_81.Thm_GlobalTheory_FockAlg_MinFirst_ker_stable1
import Theorems.hex_88.hex_f7.Thm_GlobalTheory_FockAlg_MinFirst_ker_stable2
import Theorems.hex_b2.hex_ee.Thm_GlobalTheory_FockAlg_MinFirst_subset_genSub
import Theorems.hex_c5.hex_87.Thm_GlobalTheory_FockAlg_MinFirst_genSub_stable
import Theorems.hex_50.hex_07.Thm_GlobalTheory_FockAlg_MinFirst_hw_mem
import Theorems.hex_9b.hex_68.Thm_GlobalTheory_FockPolGK_pol_locFin_weights
import Theorems.hex_ef.hex_17.Thm_GlobalTheory_Harm_IsPerp_act
import Theorems.hex_d2.hex_b4.Thm_GlobalTheory_T_fockHarmonics_graded_compactStable


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions.TH Formalism.MainNotions.SchurIrreducible GlobalTheory.FockAlg MvPolynomial
noncomputable section
open GlobalTheory.FockAlg.MinFirst
namespace GlobalTheory.FockAlg
theorem _root_.solution : ∀ (p q r s : ℕ) (M1 : GKMod p q) (M2 : GKMod r s) (f : Pol p q r s →ₗ[ℂ] TensorProduct ℂ M1.V M2.V), IrrGK M1 → AdmGK M1 → Intw M1 M2 f → f ≠ 0 → ∀ (μ : Ix p q → ℚ), (∃ v, IsHW M1.act μ v) → (∀ ν w, IsHW M1.act ν w → degW (cPair r s) μ ≤ degW (cPair r s) ν) → (∃ (μ' : Ix r s → ℚ) (P : Pol p q r s), P ∈ jointHarm p q r s ∧ IsHW (fockAct1 p q r s) μ P ∧ IsHW (fockAct2 p q r s) μ' P ∧ f P ≠ 0) ∧ ∀ P, OfType (fockAct1 p q r s) μ P → f P ∈ Submodule.map f (genSub (fockAct2 p q r s) {Q | Q ∈ jointHarm p q r s ∧ OfType (fockAct1 p q r s) μ Q}) := by
  intro p q r s M1 M2 f hirr _ hI hf μ hμ hmin
  obtain ⟨e1, s1, s2, -⟩ := GlobalTheory.T.fockHarmonics_graded_compactStable p q r s _ (Or.inr (Or.inr rfl))
  constructor
  · obtain ⟨v, hv⟩ := hμ
    obtain ⟨P0, hP0⟩ := DFunLike.ne_iff.1 hf
    obtain ⟨g, hg, h0, hfg⟩ := exists_contr hI (P := P0) hP0
    have htop : LinearMap.range g = ⊤ := by
      refine (hirr.2 _ ?_).resolve_left fun h => h0 ?_
      · rintro Z _ ⟨y, rfl⟩
        exact ⟨_, hg Z y⟩
      · rw [← Submodule.mem_bot ℂ, ← h]; exact ⟨P0, rfl⟩
    obtain ⟨w, rfl⟩ : v ∈ LinearMap.range g := htop ▸ Submodule.mem_top
    obtain ⟨W, fW, hw, sW⟩ := ((GlobalTheory.FockPolGK.pol_locFin_weights p q r s).1 w).1
    obtain ⟨u, -, huh, e⟩ := hw_lift kLie1 wts1 g (fun Z _ => hg Z) fW sW hw hv.2
    have hex : ∃ Q ∈ jointHarm p q r s, Q ∈ hwSub (fockAct1 p q r s) μ ∧ Q ∉ LinearMap.ker f := by
      by_contra hno
      push Not at hno
      exact hv.1 (e ▸ hfg u
        (hw_mem hI hmin (LinearMap.ker f) le_rfl (fun Z P hP => ker_stable2 hI Z hP) hno huh))
    obtain ⟨Q, hQ, hQh, hQf⟩ := hex
    obtain ⟨U, fU, hU, sU⟩ := ((GlobalTheory.FockPolGK.pol_locFin_weights p q r s).2 Q).1
    have sH : KStable (fockAct2 p q r s) (hwSub (fockAct1 p q r s) μ) := fun Z _ w hw =>
      hw_map (fockAct2 p q r s Z) (fun Y _ v => fockAct1_fockAct2_commute Y Z v) hw
    obtain ⟨ν, P, hP, hhw, hN⟩ := exists_hw_notMem kLie2 wts2
      (W := U ⊓ (Submodule.span ℂ (jointHarm p q r s) ⊓ hwSub (fockAct1 p q r s) μ))
      (N := LinearMap.ker f) inferInstance (kStable_inf sU (kStable_inf s2 sH))
      (fun Z _ P hP => ker_stable2 hI Z hP)
      (fun h => hQf (h ⟨hU, Submodule.subset_span hQ, hQh⟩))
    exact ⟨ν, P, e1 ▸ hP.2.1, ⟨hhw.1, hP.2.2⟩, hhw, hN⟩
  · intro P ⟨W, fW, hP, sW, hW⟩
    set S := {Q | Q ∈ jointHarm p q r s ∧ OfType (fockAct1 p q r s) μ Q} with hS
    rw [← Submodule.mem_comap, Submodule.comap_map_eq]
    have sG : KStable (fockAct1 p q r s) (genSub (fockAct2 p q r s) S) := by
      intro X hX y hy
      refine Submodule.mem_sInf.1 hy ((genSub (fockAct2 p q r s) S).comap (fockAct1 p q r s X))
        ⟨?_, fun Z y hy => ?_⟩
      · rintro Q ⟨hQ, U, fU, hU, sU, tU⟩
        refine subset_genSub _ S ⟨?_, U, fU, sU X hX Q hU, sU, tU⟩
        rw [← e1]
        exact s1 X hX Q (Submodule.subset_span hQ)
      · rw [Submodule.mem_comap, ← fockAct1_fockAct2_commute]
        exact genSub_stable _ _ Z hy
    have hle : W ≤ genSub (fockAct2 p q r s) S ⊔ LinearMap.ker f := by
      by_contra h
      obtain ⟨ν, u, hu, hhw, hN⟩ := exists_hw_notMem kLie1 wts1 fW sW
        (kStable_sup sG fun Z _ P hP => ker_stable1 hI Z hP) h
      obtain rfl := hW ν u hu hhw
      refine hN (hw_mem hI hmin _ le_sup_right ?_ ?_ hhw.2)
      · intro Z y hy
        obtain ⟨a, ha, b, hb, rfl⟩ := Submodule.mem_sup.1 hy
        rw [map_add]
        exact Submodule.add_mem_sup (genSub_stable _ _ Z ha) (ker_stable2 hI Z hb)
      · exact fun Q hQ hh => Submodule.mem_sup_left (subset_genSub _ S ⟨hQ, ofType_of_hw hh⟩)
    exact hle hP
end GlobalTheory.FockAlg
