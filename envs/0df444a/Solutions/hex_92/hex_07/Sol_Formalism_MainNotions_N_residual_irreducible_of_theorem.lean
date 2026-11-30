-- Prove2me | solution 1 for Formalism.MainNotions.N.residual_irreducible_of_theorem
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-28T03:27:43.456386+00:00
-- url     : https://prove2.me/submissions/649dd7d8-d10c-4729-a90b-d2ff00701849

import Definitions.hex_8d.hex_d5.Def_Formalism_SharpRestriction_LevelLetterCocycles_JointConditionsZpowers_ResidualIrreducibleRankR
import Definitions.hex_8d.hex_37.Def_Formalism_SharpRestriction_LevelLetterCocycles_JointConditionsZpowers_IrreducibilityOfTheoremThree
import Definitions.hex_65.hex_c4.Def_Formalism_SharpRestriction_LevelLetterCocycles_ArithmeticCylinders
import Definitions.hex_da.hex_20.Def_Formalism_SharpRestriction_LevelLetterCocycles_JointConditionsZpowers_ResidualIrreducibleOfTheorem
import Theorems.hex_ba.hex_45.Thm_Formalism_MainNotions_N_mapRep_twGL_coe
import Theorems.hex_1b.hex_b5.Thm_Formalism_MainNotions_N_irredOn_twGL
import Theorems.hex_78.hex_b3.Thm_Formalism_MainNotions_N_placesOver_finite_joint_conditions_zpowers
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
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


section
noncomputable section
namespace Formalism.MainNotions.N
open Formalism.BasicNotions Formalism.ConjugateSelfDual ReciprocityTheory.Gal Polynomial
open NumberField IsDedekindDomain
private theorem charpoly_eq_of_frob_on_split_places (D : D7) {k : Type} [Field k] {n : ℕ}
    (hC : ∀ Sg : Set (PlE D.host), Sg.Finite →
      closure {σ : G D.host.E D.nd.Om | ∃ w ∉ Sg, IsSplitPl D.host w ∧ ∃ B : ValuationSubring D.nd.Om,
        IsPlaceOver (F := D.host.E) B w ∧ IsFrob (F := D.host.E) B (normV w) σ} = Set.univ)
    (rb rb' : G D.host.E D.nd.Om →* GL (Fin n) k)
    (ho : IsOpen (rb.ker : Set (G D.host.E D.nd.Om))) (ho' : IsOpen (rb'.ker : Set (G D.host.E D.nd.Om)))
    (Sg : Set (PlE D.host)) (hSg : Sg.Finite)
    (hfr : ∀ w ∉ Sg, IsSplitPl D.host w → ∀ (B : ValuationSubring D.nd.Om) (σ : G D.host.E D.nd.Om),
      IsPlaceOver (F := D.host.E) B w → IsFrob (F := D.host.E) B (normV w) σ →
      ((rb σ : GL _ _) : Matrix (Fin n) (Fin n) k).charpoly = ((rb' σ : GL _ _) : Matrix (Fin n) (Fin n) k).charpoly)
    (g : G D.host.E D.nd.Om) :
    ((rb g : GL _ _) : Matrix (Fin n) (Fin n) k).charpoly = ((rb' g : GL _ _) : Matrix (Fin n) (Fin n) k).charpoly := by

  have hcl : IsClosed {g' : G D.host.E D.nd.Om |
      ((rb g' : GL _ _) : Matrix (Fin n) (Fin n) k).charpoly = ((rb' g' : GL _ _) : Matrix (Fin n) (Fin n) k).charpoly} := by
    rw [← isOpen_compl_iff, isOpen_iff_forall_mem_open]
    intro g0 hg0
    refine ⟨(fun k => g0 * k) '' ((rb.ker ⊓ rb'.ker : Subgroup (G D.host.E D.nd.Om)) : Set (G D.host.E D.nd.Om)),
      ?_, ?_, ⟨1, Subgroup.one_mem _, mul_one g0⟩⟩
    · rintro _ ⟨k, hk, rfl⟩ hgk
      obtain ⟨hk1, hk2⟩ := Subgroup.mem_inf.mp hk
      rw [MonoidHom.mem_ker] at hk1 hk2
      apply hg0
      simpa only [Set.mem_setOf_eq, map_mul, hk1, hk2, mul_one] using hgk
    · refine isOpenMap_mul_left g0 _ ?_
      rw [Subgroup.coe_inf]
      exact ho.inter ho'
  have hg : g ∈ closure {σ : G D.host.E D.nd.Om | ∃ w ∉ Sg, IsSplitPl D.host w ∧ ∃ B : ValuationSubring D.nd.Om,
      IsPlaceOver (F := D.host.E) B w ∧ IsFrob (F := D.host.E) B (normV w) σ} := by
    rw [hC _ hSg]
    exact Set.mem_univ g
  refine closure_minimal ?_ hcl hg
  rintro σ ⟨w, hw, hsp, B, hB, hF⟩
  exact hfr w hw hsp B σ hB hF
end Formalism.MainNotions.N
end
end

set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.N
open Formalism.BasicNotions Formalism.ConjugateSelfDual ReciprocityTheory.Gal Polynomial
open NumberField IsDedekindDomain
namespace Formalism.MainNotions.N
theorem _root_.solution (D : D7) (h3p : Formalism.MainNotions.ArithmeticCylinders.TheoremThreePrime D) (hAN : Formalism.MainNotions.SumRepresentations.adm5 D)
    (hBN : LitBNIrr (G D.host.E D.nd.Om)) (hrho : GlobalDatumResidualRepCondition D) (hdz : GlobalDatumDepthZeroCondition D) :
    ResidualIrreducibleRankR D := by
  intro a hHG rb hrb
  obtain ⟨x, hx⟩ := hHG
  have hx' := hx
  obtain ⟨-, Sig, hSig, hgood⟩ := hx'
  obtain ⟨ρ, ξ, hrep, hξ, hrx⟩ := hrho a x hx Sig hSig hgood
  have hBB : Disjoint (Formalism.CyclotomicNorms.BB D.R.r (D.host.g 0)) (Formalism.CyclotomicNorms.BB D.R.r (D.host.g 1)) := D.ntypes.BB_disj
  have H3 := (h3p hBB a Sig ⟨x, hSig⟩ (hdz a x hx Sig hSig) hgood).2 ρ hrep

  have hm : IsOpen ((IsLocalRing.maximalIdeal (D.nd.O a) : Ideal (D.nd.O a)) : Set (D.nd.O a)) := by
    simpa using (isAdic_iff.mp (D.nd.O_adic a)).1 1

  have hker : IsOpen ((mapRep (IsLocalRing.residue (D.nd.O a)) (Formalism.MainNotions.SumRepresentations.At.twGL ρ ξ)).ker :
      Set (G D.host.E D.nd.Om)) := by
    have hset : ((mapRep (IsLocalRing.residue (D.nd.O a)) (Formalism.MainNotions.SumRepresentations.At.twGL ρ ξ)).ker : Set (G D.host.E D.nd.Om)) =
        ⋂ i, ⋂ j, (fun g => ((Formalism.MainNotions.SumRepresentations.At.twGL ρ ξ g : GL (Fin D.R.r) (D.nd.O a)) :
          Matrix (Fin D.R.r) (Fin D.R.r) (D.nd.O a)) i j - (1 : Matrix (Fin D.R.r) (Fin D.R.r) (D.nd.O a)) i j) ⁻¹'
          ((IsLocalRing.maximalIdeal (D.nd.O a) : Ideal (D.nd.O a)) : Set (D.nd.O a)) := by
      ext g
      simp only [SetLike.mem_coe, MonoidHom.mem_ker, Set.mem_iInter, Set.mem_preimage]
      rw [Units.ext_iff, ← Matrix.ext_iff]
      refine forall_congr' fun i => forall_congr' fun j => ?_
      have h1 : ((1 : GL (Fin D.R.r) (IsLocalRing.ResidueField (D.nd.O a))) :
          Matrix (Fin D.R.r) (Fin D.R.r) (IsLocalRing.ResidueField (D.nd.O a))) i j =
          IsLocalRing.residue (D.nd.O a) ((1 : Matrix (Fin D.R.r) (Fin D.R.r) (D.nd.O a)) i j) := by
        rw [Units.val_one, Matrix.one_apply, Matrix.one_apply]
        split_ifs <;> simp
      rw [h1]
      exact Ideal.Quotient.eq
    rw [hset]
    refine isOpen_iInter_of_finite fun i => isOpen_iInter_of_finite fun j => ?_
    exact hm.preimage ((hrx.1.matrix_elem i j).sub continuous_const)

  have hcp : ∀ g, ((rb g : GL _ _) : Matrix (Fin D.R.r) (Fin D.R.r) (IsLocalRing.ResidueField (D.nd.O a))).charpoly =
      ((mapRep (IsLocalRing.residue (D.nd.O a)) (Formalism.MainNotions.SumRepresentations.At.twGL ρ ξ) g : GL _ _) :
        Matrix (Fin D.R.r) (Fin D.R.r) (IsLocalRing.ResidueField (D.nd.O a))).charpoly := by
    refine charpoly_eq_of_frob_on_split_places D hAN.2.2.1 _ _ hrb.1 hker
      (placesOver D.host.E (D.nd.l a) ∪ ↑(D.nd.S a) ∪ ↑(D.nd.Q a))
      (((placesOver_finite_joint_conditions_zpowers D.host.E (D.nd.l a) (D.nd.lPrime a).out.ne_zero).union
        (D.nd.S a).finite_toSet).union (D.nd.Q a).finite_toSet) ?_
    intro w hw hsp B σ hB hF
    simp only [Set.mem_union, not_or, Finset.mem_coe] at hw
    have hso : SplitOut D.nd a w := ⟨hsp, hw.1.1, hw.1.2, hw.2⟩
    have e1 := hrb.2 x w hso B σ hB hF
    have e2 := congrArg (Polynomial.map (IsLocalRing.residue (D.nd.O a))) (hrx.2.2 w hso B σ hB hF)
    rw [Polynomial.map_mul, ← Matrix.charpoly_map, Polynomial.map_prod] at e2
    simp only [Polynomial.map_sub, Polynomial.map_X, Polynomial.map_C] at e2
    exact mul_right_cancel₀ (Polynomial.Monic.ne_zero
      (Polynomial.monic_prod_of_monic _ _ (fun c _ => Polynomial.monic_X_sub_C _))) (e1.trans e2.symm)
  have hcomp : mapRep (D.naut.kFbar a) (mapRep (IsLocalRing.residue (D.nd.O a)) (Formalism.MainNotions.SumRepresentations.At.twGL ρ ξ)) =
      mapRep ((D.naut.kFbar a).comp (IsLocalRing.residue (D.nd.O a))) (Formalism.MainNotions.SumRepresentations.At.twGL ρ ξ) := by
    ext g i j
    simp [mapRep]
  have hirr0 : Formalism.CyclotomicNorms.IrredOn (mapRep (D.naut.kFbar a)
      (mapRep (IsLocalRing.residue (D.nd.O a)) (Formalism.MainNotions.SumRepresentations.At.twGL ρ ξ))) ⊤ := by
    rw [hcomp]
    exact irredOn_twGL _ ρ ξ H3.1
  refine ⟨hBN (D.nd.l a) D.R.r _ _ ?_ hirr0, ?_⟩
  · intro g
    have e := congrArg (Polynomial.map (D.naut.kFbar a)) (hcp g)
    rw [← Matrix.charpoly_map, ← Matrix.charpoly_map] at e
    exact e
  · intro k hk v hv

    have hvS : v ∈ D.nd.S a := by
      rw [D.nd.S_def]
      refine ⟨?_, ?_⟩
      · fin_cases k
        · exact Or.inl hv
        · exact Or.inr (Or.inl hv)
      · intro hvl
        have hcop : IsCoprime ((D.host.g k : ℤ)) ((D.nd.l a : ℤ)) :=
          Nat.isCoprime_iff_coprime.mpr
            ((Nat.coprime_primes (D.host.g_prime k) (D.nd.lPrime a).out).mpr (Ne.symm hk))
        obtain ⟨u, u', huu⟩ := hcop.map (Int.castRingHom (𝓞 D.host.E))
        simp only [eq_intCast, Int.cast_natCast] at huu
        have h1 : (1 : 𝓞 D.host.E) ∈ v.asIdeal := by
          rw [← huu]
          exact v.asIdeal.add_mem (v.asIdeal.mul_mem_left u hv) (v.asIdeal.mul_mem_left u' hvl)
        exact v.isPrime.ne_top ((Ideal.eq_top_iff_one _).mpr h1)
    have hT := D.nd.restN_tameGenerator_generates a v (Or.inl hvS)
    have hξ1 : ξ (D.nd.gam0 a v) = 1 := hξ k hk v hv _ hT.1
    have hnr := H3.2.2 k hk v hv hT.2
    intro hroot
    apply hnr
    rw [hcp] at hroot
    have hr0 : ((mapRep (IsLocalRing.residue (D.nd.O a)) (Formalism.MainNotions.SumRepresentations.At.twGL ρ ξ) (D.nd.gam0 a v) : GL _ _) :
        Matrix (Fin D.R.r) (Fin D.R.r) (IsLocalRing.ResidueField (D.nd.O a))) =
        ((mapRep (IsLocalRing.residue (D.nd.O a)) ρ (D.nd.gam0 a v) : GL _ _) :
        Matrix (Fin D.R.r) (Fin D.R.r) (IsLocalRing.ResidueField (D.nd.O a))) := by
      rw [mapRep_twGL_coe, hξ1]
      simp
    rw [hr0] at hroot
    have h2 := hroot.map (f := D.naut.kFbar a)
    rw [← Matrix.charpoly_map] at h2
    exact h2
end Formalism.MainNotions.N
