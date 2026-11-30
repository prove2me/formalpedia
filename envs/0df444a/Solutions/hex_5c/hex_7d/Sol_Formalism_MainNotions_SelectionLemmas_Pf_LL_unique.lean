-- Prove2me | solution 1 for Formalism.MainNotions.SelectionLemmas.Pf.LL_unique
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-28T22:18:03.658918+00:00
-- url     : https://prove2.me/submissions/84cad7aa-4ecc-4c26-ac3a-a2848185c354

import Definitions.hex_3f.hex_2c.Def_Formalism_SharpRestriction_GrowthBounds_SegmentDegree_DiscriminantMultihomogeneous
import Definitions.hex_66.hex_9d.Def_Formalism_SharpRestriction_GrowthBounds_SegmentDegree_TopOccursInAtMostTwoSegments
import Definitions.hex_b0.hex_c6.Def_Formalism_SharpRestriction_GrowthBounds_SegmentDegree_TopDegreeComparison
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_0a.hex_70.Thm_Formalism_MainNotions_G_Joints_StandardMonomialSpace_SuppIn_zero
import Theorems.hex_c2.hex_cf.Thm_Formalism_MainNotions_G_KapIDef_mem_Icc
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_c8.hex_8d.Thm_Formalism_MainNotions_SelectionLemmas_Pf_posOf_val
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
import Theorems.hex_ab.hex_6d.Thm_Reformulated_AutPerF_Bst_induction_on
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
open Formalism Formalism.MainNotions Formalism.MainNotions.SelectionLemmas Formalism.MainNotions.SelectionLemmas.Pf
open Formalism.MainNotions.G Formalism.MainNotions.SelectionLemmas Formalism.MainNotions.G.Joints.StandardMonomialSpace
variable {n' r : ℕ} [NeZero n'] [NeZero r] {F : Frames n' r} {L₁ N₁ : ℕ}
namespace Formalism.MainNotions.SelectionLemmas.Pf
theorem _root_.solution (hV : F.Valid L₁ N₁) (j0 : ℕ) (hj0 : j0 < F.J) (z : ℤ) (hz : z ∈ F.LLset (j0 : ℤ))
    (j : ℕ) (hj : j < F.J) (x : ℤ) (hx : x ∈ F.letters (j : ℤ)) (hxz : posOf n' x = posOf n' z) :
    j = j0 ∧ x = z := by
  obtain ⟨hJ, hper, hinc, hgap, -, -, -, -, -⟩ := hV

  have hperT : ∀ t : ℤ, ∀ (j' : ℤ) i, F.fr (j' + t * F.J) i = F.fr j' i + t * n' := by
    intro t
    induction t using Int.induction_on with
    | zero => intro j' i; simp
    | succ t ih =>
      intro j' i
      have e : j' + (t + 1) * F.J = (j' + t * F.J) + F.J := by ring
      rw [e, hper, ih]
      ring
    | pred t ih =>
      intro j' i
      have e1 := hper (j' + (-(t : ℤ) - 1) * F.J) i
      have e : j' + (-(t : ℤ) - 1) * F.J + F.J = j' + -(t : ℤ) * F.J := by ring
      rw [e, ih] at e1
      linarith

  have hin : ∀ (j' : ℤ) (i : ℕ), i ≤ r - 1 → F.fr j' 0 ≤ F.fr j' i := by
    intro j' i
    induction i with
    | zero => intro _; exact le_rfl
    | succ i ih =>
      intro hi
      have := hinc j' i (by omega)
      linarith [ih (by omega)]
  have hr0 : ∀ j' : ℤ, F.fr j' 0 ≤ F.fr j' (r - 1) := fun j' => hin j' (r - 1) le_rfl
  have mono0 : StrictMono (fun j' : ℤ => F.fr j' 0) :=
    strictMono_int_of_lt_succ (fun j' => by have := hgap j'; have := hr0 j'; linarith)
  have monoL : StrictMono (fun j' : ℤ => F.fr j' (r - 1)) :=
    strictMono_int_of_lt_succ (fun j' => by have := hgap j'; have := hr0 (j' + 1); linarith)

  have key : ∀ (g j' : ℤ) (y : ℤ), F.fr (g - 1) (r - 1) < y → y < F.fr g 0 →
      F.fr (j' - 1) 0 ≤ y → y ≤ F.fr j' (r - 1) → j' = g := by
    intro g j' y h1 h2 h3 h4
    rcases lt_trichotomy j' g with h | h | h
    · exfalso
      have := monoL.monotone (show j' ≤ g - 1 by omega)
      linarith
    · exact h
    · exfalso
      have := mono0.monotone (show g ≤ j' - 1 by omega)
      linarith

  simp only [Frames.LLset, Finset.mem_filter, Finset.mem_Ioo] at hz
  simp only [Frames.letters, Finset.mem_filter, Finset.mem_Icc] at hx
  obtain ⟨⟨hz1, hz2⟩, -⟩ := hz
  obtain ⟨⟨hx1, hx2⟩, -⟩ := hx
  have hmod : x % (n' : ℤ) = z % (n' : ℤ) := by
    rw [← posOf_val, ← posOf_val, hxz]
  obtain ⟨t, ht⟩ := Int.ModEq.dvd hmod

  have hxt : x = z + (-t) * n' := by linarith
  have g1 := hperT (-t) ((j0 : ℤ) - 1) (r - 1)
  have g2 := hperT (-t) (j0 : ℤ) 0
  have e1 : (j0 : ℤ) - 1 + -t * F.J = ((j0 : ℤ) + -t * F.J) - 1 := by ring
  rw [e1] at g1
  have hjj := key ((j0 : ℤ) + -t * F.J) (j : ℤ) x (by rw [g1, hxt]; linarith) (by rw [g2, hxt]; linarith) hx1 hx2
  have hJ1 : (1 : ℤ) ≤ F.J := by exact_mod_cast hJ
  have ht0 : t = 0 := by
    have hj' : (j : ℤ) < F.J := by exact_mod_cast hj
    have hj0' : (j0 : ℤ) < F.J := by exact_mod_cast hj0
    rcases lt_trichotomy t 0 with h | h | h
    · exfalso
      have : (1 : ℤ) ≤ -t := by omega
      nlinarith
    · exact h
    · exfalso
      have : (1 : ℤ) ≤ t := by omega
      nlinarith
  subst ht0
  constructor
  · simp at hjj
    exact_mod_cast hjj
  · simpa using hxt
end Formalism.MainNotions.SelectionLemmas.Pf
