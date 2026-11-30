-- Prove2me | solution 1 for PI.TermsAtPtFiniteW.shortFin_holds
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-29T12:41:23.487258+00:00
-- url     : https://prove2.me/submissions/7604b53a-06f5-422c-a48e-09670eefdda9

import Mathlib
import Definitions.hex_e5.hex_fe.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_TermsFiniteAtPoint_CarrierRow
import Definitions.hex_f7.hex_08.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_TermsFiniteAtPoint_DShort
import Theorems.hex_9b.hex_8b.Thm_PI_TermsAtPtFiniteW_qcs_bound
import Theorems.hex_f6.hex_f7.Thm_PI_TermsAtPtFiniteW_trace_pos_of_re_pos
import Theorems.hex_7c.hex_5b.Thm_PI_TermsAtPtFiniteW_exists_common_den
import Theorems.hex_a9.hex_46.Thm_PI_TermsAtPtFiniteW_eq_of_trace_basis
import Theorems.hex_5d.hex_bc.Thm_PI_TermsAtPtFiniteW_trace_int_of_isIntegral
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_3d.hex_2b.Thm_Formalism_GradedWeylDivisibility_CoeffHom_mul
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



set_option autoImplicit false
noncomputable section
open scoped Classical
open PI PI.TermsAtPtFiniteW
open NumberField Formalism.BasicNotions
namespace PI.TermsAtPtFiniteW
theorem _root_.solution : ShortFin := by
  intro E _ _ _ S Λ hΛ P hpos c
  have hsl : ∀ (q : ℚ) (x y : S.V),
      S.hT (algebraMap ℚ E q • x) y = algebraMap ℚ E q * S.hT x y := by
    intro q x y
    rw [LinearMap.map_smulₛₗ₂, starRingEnd_apply, eq_ratCast, star_ratCast, smul_eq_mul]
  have hsr : ∀ (q : ℚ) (x y : S.V),
      S.hT x (algebraMap ℚ E q • y) = algebraMap ℚ E q * S.hT x y := by
    intro q x y
    rw [LinearMap.map_smul, smul_eq_mul]
  have htq : ∀ (q : ℚ) (z : E),
      Algebra.trace ℚ E (algebraMap ℚ E q * z) = q * Algebra.trace ℚ E z := by
    intro q z
    rw [← Algebra.smul_def, LinearMap.map_smul, smul_eq_mul]
  letI : Module ℚ P := Module.compHom P (algebraMap ℚ E)
  haveI : IsScalarTower ℚ E P := ⟨fun q e x => by
    show (q • e) • x = algebraMap ℚ E q • (e • x)
    rw [Algebra.smul_def, mul_smul]⟩
  haveI : FiniteDimensional ℚ P := Module.Finite.trans E P
  have hcoe : ∀ (q : ℚ) (x : P), ((q • x : P) : S.V) = algebraMap ℚ E q • (x : S.V) :=
    fun q x => rfl
  let B : LinearMap.BilinForm ℚ P := LinearMap.mk₂ ℚ
    (fun x y : P => Algebra.trace ℚ E (S.hT x y) + Algebra.trace ℚ E (S.hT y x))
    (fun x1 x2 y => by simp only [Submodule.coe_add, map_add, LinearMap.add_apply]; ring)
    (fun q x y => by simp only [hcoe, hsl, hsr, htq, smul_eq_mul]; ring)
    (fun x y1 y2 => by simp only [Submodule.coe_add, map_add, LinearMap.add_apply]; ring)
    (fun q x y => by simp only [hcoe, hsl, hsr, htq, smul_eq_mul]; ring)
  have hBapp : ∀ x y : P,
      B x y = Algebra.trace ℚ E (S.hT x y) + Algebra.trace ℚ E (S.hT y x) := fun x y => rfl
  have hsym : ∀ x y : P, B x y = B y x := fun x y => by rw [hBapp, hBapp]; ring
  have hp : ∀ x : P, x ≠ 0 → 0 < B x x := by
    intro x hx
    have hx' : (x : S.V) ≠ 0 := by
      intro h; apply hx; exact Subtype.ext h
    have := trace_pos_of_re_pos _ (hpos x x.2 hx')
    rw [hBapp]; linarith

  obtain ⟨sg, hsg⟩ := hΛ.fg
  obtain ⟨d, hd0, hd⟩ :=
    exists_common_den (sg.biUnion fun g => Finset.univ.image fun j => S.frame.repr g j)
  have hΛint : ∀ x ∈ Λ, ∀ j, IsIntegral ℤ ((d : E) * S.frame.repr x j) := by
    intro x hx
    rw [← hsg] at hx
    induction hx using Submodule.span_induction with
    | mem g hg =>
      intro j
      exact hd _ (Finset.mem_biUnion.2 ⟨g, hg, Finset.mem_image.2 ⟨j, Finset.mem_univ _, rfl⟩⟩)
    | zero => intro j; simpa using (isIntegral_zero : IsIntegral ℤ (0 : E))
    | add x y _ _ hx hy =>
      intro j
      simp only [map_add, Finsupp.add_apply, mul_add]
      exact (hx j).add (hy j)
    | smul a x _ hx =>
      intro j
      rw [← algebraMap_smul E a x, map_smul, Finsupp.smul_apply, smul_eq_mul, mul_left_comm]
      exact (RingOfIntegers.isIntegral_coe a).mul (hx j)

  let Φ : S.V → Fin S.rank × Module.Free.ChooseBasisIndex ℤ (𝓞 E) → ℚ := fun x p =>
    Algebra.trace ℚ E (integralBasis E p.2 * ((d : E) * S.frame.repr x p.1))
  have hlin : ∀ p, ∃ f : P →ₗ[ℚ] ℚ, ∀ x : P, f x = Φ x p := by
    intro p
    refine ⟨{ toFun := fun x => Φ x p, map_add' := ?_, map_smul' := ?_ }, fun x => rfl⟩
    · intro x y
      simp only [Φ, Submodule.coe_add, map_add, Finsupp.add_apply, mul_add]
    · intro q x
      simp only [Φ, hcoe, map_smul, Finsupp.smul_apply, smul_eq_mul, RingHom.id_apply]
      rw [← htq]
      congr 1
      ring
  choose f hf using hlin
  choose K hK using fun p => qcs_bound B hsym hp (f p)
  have hint : ∀ x ∈ Λ, ∀ p, ∃ n : ℤ, (n : ℚ) = Φ x p := by
    intro x hx p
    have hμ : IsIntegral ℤ (integralBasis E p.2) := by
      rw [integralBasis_apply]; exact RingOfIntegers.isIntegral_coe _
    exact trace_int_of_isIntegral _ (hμ.mul (hΛint x hx p.1))
  let R : Fin S.rank × Module.Free.ChooseBasisIndex ℤ (𝓞 E) → ℤ := fun p =>
    ⌈K p * (2 * Algebra.trace ℚ E c)⌉
  refine Set.Finite.of_injOn (f := Φ)
    (t := Set.pi Set.univ fun p => ((Int.cast : ℤ → ℚ) '' Set.Icc (-R p) (R p))) ?_ ?_
    (Set.Finite.pi fun p => (Set.finite_Icc _ _).image _)
  · rintro x ⟨hxΛ, hxP, hxc⟩ p _
    obtain ⟨n, hn⟩ := hint x hxΛ p
    have hB : B ⟨x, hxP⟩ ⟨x, hxP⟩ = 2 * Algebra.trace ℚ E c := by
      rw [hBapp]; simp only [hxc]; ring
    have h1 : (Φ x p) ^ 2 ≤ K p * (2 * Algebra.trace ℚ E c) := by
      have := hK p ⟨x, hxP⟩
      rw [hf, hB] at this
      exact this
    have h2 : ((n ^ 2 : ℤ) : ℚ) ≤ (R p : ℚ) := by
      push_cast
      rw [hn]
      exact h1.trans (Int.le_ceil _)
    have h3 : n ^ 2 ≤ R p := by exact_mod_cast h2
    refine ⟨n, ⟨?_, ?_⟩, hn⟩
    · rcases le_or_gt n 0 with h | h <;> nlinarith
    · rcases le_or_gt n 0 with h | h <;> nlinarith
  · rintro x ⟨hxΛ, -, -⟩ y ⟨hyΛ, -, -⟩ hxy
    apply S.frame.ext_elem
    intro j
    have hj : (d : E) * S.frame.repr x j = (d : E) * S.frame.repr y j :=
      eq_of_trace_basis _ _ (fun k => congrFun hxy (j, k))
    exact mul_left_cancel₀ (Int.cast_ne_zero.2 hd0) hj
end PI.TermsAtPtFiniteW
