-- Prove2me | solution 1 for Formalism.MainNotions.G.Joints.StandardMonomialSpace.proj_claimA
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-28T20:55:52.086865+00:00
-- url     : https://prove2.me/submissions/ceea208d-e9ef-4e93-b37b-ce3922cee8e5

import Definitions.hex_32.hex_bc.Def_Formalism_SharpRestriction_GrowthBounds_ValuationLowestDegreeRename
import Definitions.hex_a4.hex_dc.Def_Formalism_SharpRestriction_GrowthBounds_SourceCleaning
import Definitions.hex_ef.hex_5e.Def_Formalism_SharpRestriction_GrowthBounds_ValuationLowestDegreeMapFractionField
import Theorems.hex_0a.hex_70.Thm_Formalism_MainNotions_G_Joints_StandardMonomialSpace_SuppIn_zero
import Theorems.hex_fa.hex_5b.Thm_Formalism_MainNotions_G_Joints_StandardMonomialSpace_SuppIn_add
import Theorems.hex_4b.hex_ce.Thm_Formalism_MainNotions_G_Joints_StandardMonomialSpace_suppProj_mem
import Theorems.hex_95.hex_2c.Thm_Formalism_MainNotions_G_Joints_StandardMonomialSpace_suppProj_of_mem
import Theorems.hex_71.hex_9d.Thm_Formalism_MainNotions_G_Joints_StandardMonomialSpace_proj_suppProj_map
import Theorems.hex_4e.hex_66.Thm_Formalism_MainNotions_G_Joints_StandardMonomialSpace_proj_exists_sum
import Theorems.hex_af.hex_8c.Thm_Formalism_MainNotions_G_Joints_StandardMonomialSpace_proj_word_biPol
import Theorems.hex_de.hex_6c.Thm_Formalism_MainNotions_G_Joints_StandardMonomialSpace_proj_sup
import Theorems.hex_14.hex_1d.Thm_Formalism_MainNotions_G_Joints_StandardMonomialSpace_proj_words
import Theorems.hex_31.hex_97.Thm_Formalism_MainNotions_G_Joints_StandardMonomialSpace_proj_segPairs_hasPaths
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_f6.hex_58.Thm_Formalism_MainNotions_G_KapIDef_mem
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_17.hex_5b.Thm_Reformulated_AutPerF_AinfInv_liftFracWitt_algebraMap
import Theorems.hex_6e.hex_fa.Thm_Reformulated_AutPerF_Ainf_ofWitt_teichmuller
import Theorems.hex_cd.hex_fd.Thm_Reformulated_AutPerF_Ainf_theta_xi
import Theorems.hex_a8.hex_6a.Thm_Reformulated_AutPerF_Bcris_logTeich_one
import Theorems.hex_b8.hex_3c.Thm_Reformulated_AutPerF_BdRPlus_mapEquiv_apply
import Theorems.hex_ec.hex_21.Thm_Reformulated_AutPerF_BdRPlus_thetaC_wittSection
import Theorems.hex_c9.hex_36.Thm_Reformulated_AutPerF_BdR_map_algebraMap
import Theorems.hex_24.hex_3f.Thm_Reformulated_AutPerF_BdR_map_algebraMap_padic
import Theorems.hex_66.hex_ea.Thm_Reformulated_AutPerF_BdR_map_refl
import Theorems.hex_54.hex_a7.Thm_Reformulated_AutPerF_Bst_frob_algebraMap
import Theorems.hex_4b.hex_33.Thm_Reformulated_AutPerF_Bst_frob_algebraMap_padic
import Theorems.hex_a9.hex_03.Thm_Reformulated_AutPerF_Bst_frob_logFlat
import Theorems.hex_b9.hex_38.Thm_Reformulated_AutPerF_Bst_map_algebraMap
import Theorems.hex_b2.hex_9e.Thm_Reformulated_AutPerF_Bst_map_algebraMap_padic
import Theorems.hex_7c.hex_95.Thm_Reformulated_AutPerF_Bst_map_id
import Theorems.hex_00.hex_38.Thm_Reformulated_AutPerF_Bst_map_logFlat
import Theorems.hex_51.hex_36.Thm_Reformulated_AutPerF_Bst_monodromy_algebraMap
import Theorems.hex_32.hex_c0.Thm_Reformulated_AutPerF_Bst_monodromy_logFlat
import Theorems.hex_2e.hex_0c.Thm_Reformulated_AutPerF_OCK_coe_ofInteger
import Theorems.hex_c4.hex_d8.Thm_Reformulated_AutPerF_awayMap_algebraMap
import Theorems.hex_31.hex_43.Thm_Reformulated_AutPerF_fracWittLift_algebraMap
import Theorems.hex_b5.hex_a0.Thm_Reformulated_AutPerF_thetaC_padicAlgClToBdRPlus
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] Formalism.FrobeniusOrbits.galEquiv_apply
attribute [local simp] Formalism.GaloisCohomology.scalRep_apply
attribute [local simp] Formalism.GradedWeylDivisibility.rowDivL_apply
attribute [local simp] Formalism.HC.Frame.iotaInv_iota
attribute [local simp] Formalism.HC.Frame.iota_iotaInv
attribute [local simp] Formalism.MainNotions.S.Loc.Pt.cast_blocks
attribute [local simp] Reformulated.AutPerF.Ainf.ofWitt_teichmuller
attribute [local simp] Reformulated.AutPerF.Ainf.theta_xi
attribute [local simp] Reformulated.AutPerF.AinfInv.liftFracWitt_algebraMap
attribute [local simp] Reformulated.AutPerF.Bcris.logTeich_one
attribute [local simp] Reformulated.AutPerF.BdR.map_algebraMap
attribute [local simp] Reformulated.AutPerF.BdR.map_algebraMap_padic
attribute [local simp] Reformulated.AutPerF.BdR.map_refl
attribute [local simp] Reformulated.AutPerF.BdRPlus.mapEquiv_apply
attribute [local simp] Reformulated.AutPerF.BdRPlus.thetaC_wittSection
attribute [local simp] Reformulated.AutPerF.Bst.frob_algebraMap
attribute [local simp] Reformulated.AutPerF.Bst.frob_algebraMap_padic
attribute [local simp] Reformulated.AutPerF.Bst.frob_logFlat
attribute [local simp] Reformulated.AutPerF.Bst.map_algebraMap
attribute [local simp] Reformulated.AutPerF.Bst.map_algebraMap_padic
attribute [local simp] Reformulated.AutPerF.Bst.map_id
attribute [local simp] Reformulated.AutPerF.Bst.map_logFlat
attribute [local simp] Reformulated.AutPerF.Bst.monodromy_algebraMap
attribute [local simp] Reformulated.AutPerF.Bst.monodromy_logFlat
attribute [local simp] Reformulated.AutPerF.OCK.coe_ofInteger
attribute [local simp] Reformulated.AutPerF.awayMap_algebraMap
attribute [local simp] Reformulated.AutPerF.fracWittLift_algebraMap
attribute [local simp] Reformulated.AutPerF.thetaC_padicAlgClToBdRPlus



set_option autoImplicit false
noncomputable section
open MvPolynomial
open Formalism Formalism.MainNotions Formalism.MainNotions.G Formalism.MainNotions.G.Joints Formalism.MainNotions.G.Joints.StandardMonomialSpace
open Formalism.MainNotions.G
open Formalism.MainNotions.SelectionLemmas Formalism.MainNotions.CovariantDegrees
variable {n' r : ℕ} [NeZero n'] (F : Frames n' r) (j : ℤ)
namespace Formalism.MainNotions.G.Joints.StandardMonomialSpace
theorem _root_.solution [NeZero r] {K : ℕ} [NeZero K] (O : Type) [CommRing O] [IsDomain O]
    (m : ℤ → ℤ) (th o : ℤ → ℝ)
    (hPol : ∀ (n : ℕ) [NeZero n] (b : Fin (segN F j) → ℕ) (P : PPath n (segN F j) (segLL F j) b)
      (I : ℤ → Finset (Fin n)), IsSt P.mu I → Psi O P.mu I ∈ Pol O n b)
    (hJ1 : ∀ (b' b'' : Fin (segN F j) → ℕ) (P1 : PPath r (segN F j) (segLL F j) b')
      (P2 : PPath K (segN F j) (segLL F j) b''), jointType (KK O) (segLL F j) P1.mu P2.mu ≤ biPol (KK O) b' b'')
    (hcomb : ∀ (b' b'' : Fin (segN F j) → ℕ) (P1 : PPath r (segN F j) (segLL F j) b')
      (P2 : PPath K (segN F j) (segLL F j) b''), (P1.mu, P2.mu) ∈ segPairs F j K m th o ↔
        ((P1.mu, P2.mu) ∈ segPPB F j K m th (b' + b'') ∧ ordOK F j o b' b''))
    (hpaths : ∀ (B : Fin (segN F j) → ℕ) (q : (Fin (segN F j + 1) → Fin r → ℤ) × (Fin (segN F j + 1) → Fin K → ℤ)),
      q ∈ segPPB F j K m th B → ∃ b' b'' : Fin (segN F j) → ℕ, b' + b'' = B ∧
        (∃ P1 : PPath r (segN F j) (segLL F j) b', P1.mu = q.1) ∧
        ∃ P2 : PPath K (segN F j) (segLL F j) b'', P2.mu = q.2)
    (hB3 : ∀ B : Fin (segN F j) → ℕ, (XXZ O (segPPB F j K m th B) : Set _) =
      {f | MvPolynomial.map (algebraMap O (KK O)) f ∈
        ⨆ q ∈ segPPB F j K m th B, jointType (KK O) (segLL F j) q.1 q.2})
    (f₀ : MvPolynomial (Fin (segN F j) × Fin (r + K)) O) :
    f₀ ∈ XXZ O (segPairs F j K m th o) ↔ MvPolynomial.map (algebraMap O (KK O)) f₀ ∈
      ⨆ q ∈ segPairs F j K m th o, jointType (KK O) (segLL F j) q.1 q.2 := by
  have hPB : ∀ B, ∀ q ∈ segPPB F j K m th B, proj_HasPaths (segLL F j) q := by
    intro B q hq
    obtain ⟨b', b'', -, h1, h2⟩ := hpaths B q hq
    exact ⟨b', b'', h1, h2⟩
  constructor
  · intro hf
    unfold XXZ at hf
    induction hf using Submodule.span_induction with
    | mem y hy =>
      obtain ⟨q, hq, I', I'', hI', hI'', rfl⟩ := hy
      obtain ⟨b', b'', ⟨P1, h1⟩, ⟨P2, h2⟩⟩ := proj_segPairs_hasPaths F j m th o q hq
      obtain ⟨nu, ka⟩ := q
      simp only at h1 h2 hI' hI''
      subst h1
      subst h2
      have hq' := (hcomb b' b'' P1 P2).mp hq
      have hw : PsiPl O P1.mu I' * PsiTan O P2.mu I'' ∈ biPol O b' b'' :=
        proj_word_biPol b' b'' _ (hPol r b' P1 I' hI') _ (hPol K b'' P2 I'' hI'')
      have hmem : PsiPl O P1.mu I' * PsiTan O P2.mu I'' ∈ (XXZ O (segPPB F j K m th (b' + b'')) : Set _) :=
        Submodule.subset_span ⟨(P1.mu, P2.mu), hq'.1, I', I'', hI', hI'', rfl⟩
      rw [hB3 (b' + b'')] at hmem
      have := proj_sup (segLL F j) hJ1 (segPPB F j K m th (b' + b'')) (segPairs F j K m th o) (hPB _) b' b''
        (fun P1' P2' h => (hcomb b' b'' P1' P2').mpr ⟨h, hq'.2⟩) _ hmem
      rwa [proj_suppProj_map, suppProj_of_mem _ _ _ hw] at this
    | zero => rw [map_zero]; exact Submodule.zero_mem _
    | add y z _ _ hy hz => rw [map_add]; exact Submodule.add_mem _ hy hz
    | smul c y _ hy =>
      rw [MvPolynomial.smul_eq_C_mul, map_mul, map_C, ← MvPolynomial.smul_eq_C_mul]
      exact Submodule.smul_mem _ _ hy
  · intro hf
    obtain ⟨T, hT⟩ := proj_exists_sum O f₀
    rw [hT]
    refine Submodule.sum_mem _ fun d _ => ?_
    obtain ⟨c', c''⟩ := d
    show suppProj O (biSet c' c'') f₀ ∈ XXZ O (segPairs F j K m th o)
    have hg : MvPolynomial.map (algebraMap O (KK O)) (suppProj O (biSet c' c'') f₀) =
        suppProj (KK O) (biSet c' c'') (MvPolynomial.map (algebraMap O (KK O)) f₀) :=
      (proj_suppProj_map _ _ _).symm
    by_cases hok : ordOK F j o c' c''
    · have h2 : MvPolynomial.map (algebraMap O (KK O)) (suppProj O (biSet c' c'') f₀) ∈
          ⨆ q ∈ segPPB F j K m th (c' + c''), jointType (KK O) (segLL F j) q.1 q.2 := by
        rw [hg]
        exact proj_sup (segLL F j) hJ1 (segPairs F j K m th o) (segPPB F j K m th (c' + c''))
          (proj_segPairs_hasPaths F j m th o) c' c'' (fun P1 P2 h => ((hcomb c' c'' P1 P2).mp h).1) _ hf
      have h3 : suppProj O (biSet c' c'') f₀ ∈ (XXZ O (segPPB F j K m th (c' + c'')) : Set _) := by
        rw [hB3 (c' + c'')]; exact h2
      have h4 := proj_words (segLL F j) (hPol r) (hPol K) (segPPB F j K m th (c' + c'')) (segPairs F j K m th o)
        (hPB _) c' c'' (fun P1 P2 h => (hcomb c' c'' P1 P2).mpr ⟨h, hok⟩) _ h3
      rwa [suppProj_of_mem _ _ _ (suppProj_mem O _ f₀)] at h4
    · have h2 := proj_sup (segLL F j) hJ1 (segPairs F j K m th o) ∅
        (proj_segPairs_hasPaths F j m th o) c' c'' (fun P1 P2 h => absurd ((hcomb c' c'' P1 P2).mp h).2 hok) _ hf
      rw [← hg] at h2
      simp only [Set.mem_empty_iff_false, iSup_false, iSup_bot, Submodule.mem_bot] at h2
      have h0 : suppProj O (biSet c' c'') f₀ = 0 :=
        MvPolynomial.map_injective _ (IsFractionRing.injective O (KK O)) (h2.trans (map_zero _).symm)
      rw [h0]
      exact Submodule.zero_mem _
end Formalism.MainNotions.G.Joints.StandardMonomialSpace
