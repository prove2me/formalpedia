-- Prove2me | solution 1 for P2M_ReciprocityTheory_AnForm_R_exists_closedPoint_stalk__4f0449e3f5d9
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-28T18:31:18.556915+00:00
-- url     : https://prove2.me/submissions/f47c8122-861e-47aa-a4b6-24fee9e70f01

import Definitions.hex_83.hex_ca.Def_ReciprocityTheory_AnalyticForms_RegularLocalRings_ProjDehom
import Definitions.hex_51.hex_95.Def_ReciprocityTheory_AnalyticForms_RegularLocalRings_FromSpecResidueFieldAppTopIso
import Definitions.hex_6e.hex_2a.Def_ReciprocityTheory_AnalyticForms_RegularLocalRings_StalkLoc
import Definitions.hex_49.hex_60.Def_ReciprocityTheory_AnalyticForms_RegularLocalRings_ProjHypStalk
import Theorems.hex_c9.hex_66.Thm_ReciprocityTheory_AnForm_R_mk_mem_kerPtQ
import Theorems.hex_3b.hex_58.Thm_ReciprocityTheory_AnForm_R_isLocalization_locQ
import Theorems.hex_b6.hex_ca.Thm_ReciprocityTheory_AnForm_R_gammaChart_symm_C
import Theorems.hex_8c.hex_9c.Thm_ReciprocityTheory_AnForm_R_val_const
import Theorems.hex_7a.hex_66.Thm_ReciprocityTheory_AnForm_R_val_eq_zero_iff
import Theorems.hex_84.hex_9e.Thm_ReciprocityTheory_AnForm_R_val_ringHom


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open ReciprocityTheory ReciprocityTheory.AnForm ReciprocityTheory.AnForm.R
open MvPolynomial AlgebraicGeometry CategoryTheory
noncomputable section
variable {K : Type} [Fintype K] [Nonempty K] {ι : K → Type} [∀ k, Fintype (ι k)]
namespace ReciprocityTheory.AnForm.R
theorem _root_.solution {P : Ideal (MvPolynomial (Σ k, ι k) ℂ)} (hP : IsMultiHomogIdeal P)
    (p : (k : K) → ι k) (x : projX P hP) (hx : x ∈ (chartOpen hP p).1)
    (hc : IsClosed ({x} : Set (projX P hP))) :
    ∃ y : (Σ k, ι k) → ℂ, (∀ h ∈ chartIdeal P p, eval y h = 0) ∧
      (∀ q, val (toSpecC hP) (chartCoord hP p q) x hx = y q) ∧
      Nonempty ((projX P hP).presheaf.stalk x ≃+* locQ (chartIdeal P p) y) := by
  have hU : IsAffineOpen (chartOpen hP p).1 := (chartOpen hP p).2
  obtain ⟨φ, hφ⟩ := val_ringHom (toSpecC hP) (chartOpen hP p).1 x hx hc
  let e := gammaChart hP p
  let y : (Σ k, ι k) → ℂ := fun q => val (toSpecC hP) (chartCoord hP p q) x hx
  have hψ : φ.comp (e.symm.toRingHom.comp (Ideal.Quotient.mk (chartIdeal P p))) = eval y := by
    apply MvPolynomial.ringHom_ext
    · intro c
      simp only [RingHom.comp_apply, RingEquiv.toRingHom_eq_coe, RingEquiv.coe_toRingHom, eval_C]
      rw [gammaChart_symm_C, hφ, val_const (toSpecC hP) _ x hx hc]
    · intro q
      simp only [RingHom.comp_apply, RingEquiv.toRingHom_eq_coe, RingEquiv.coe_toRingHom, eval_X]
      rw [hφ]
      rfl
  have hev : ∀ f, φ (e.symm (Ideal.Quotient.mk _ f)) = eval y f := fun f => RingHom.congr_fun hψ f
  have hzero : ∀ h ∈ chartIdeal P p, eval y h = 0 := by
    intro h hh
    rw [← hev, Ideal.Quotient.eq_zero_iff_mem.2 hh, map_zero, map_zero]
  have hI : chartIdeal P p ≤ kerPt y := fun h hh => (RingHom.mem_ker).2 (hzero h hh)
  refine ⟨y, hzero, fun q => rfl, ?_⟩
  let _ := TopCat.Presheaf.algebra_section_stalk (projX P hP).presheaf (⟨x, hx⟩ : (chartOpen hP p).1)
  have := hU.isLocalization_stalk ⟨x, hx⟩
  set Q := (hU.primeIdealOf ⟨x, hx⟩).asIdeal
  let _ := kerPtQ_isPrime hI
  have hloc := isLocalization_locQ hI
  have hQ : ∀ a, a ∈ Q ↔ φ a = 0 := by
    intro a
    rw [← IsLocalization.AtPrime.to_map_mem_maximal_iff ((projX P hP).presheaf.stalk x) Q, hφ,
      val_eq_zero_iff (toSpecC hP) a x hx hc, ← Scheme.germ_residue, CommRingCat.comp_apply]
    exact (IsLocalRing.residue_eq_zero_iff _).symm
  have key : ∀ f, e.symm (Ideal.Quotient.mk _ f) ∈ Q ↔
      Ideal.Quotient.mk (chartIdeal P p) f ∈ kerPtQ (chartIdeal P p) y := by
    intro f
    rw [hQ, hev, mk_mem_kerPtQ hI]
    rfl
  have H : Q.primeCompl.map e.toMonoidHom = (kerPtQ (chartIdeal P p) y).primeCompl := by
    ext b
    constructor
    · rintro ⟨a, ha, rfl⟩
      show e a ∉ kerPtQ _ y
      obtain ⟨f, hf⟩ := Ideal.Quotient.mk_surjective (e a)
      have ha' : a = e.symm (Ideal.Quotient.mk _ f) := by rw [hf, e.symm_apply_apply]
      rw [← hf, ← key f, ← ha']
      exact ha
    · intro hb
      obtain ⟨f, rfl⟩ := Ideal.Quotient.mk_surjective b
      refine ⟨e.symm (Ideal.Quotient.mk _ f), ?_, e.apply_symm_apply _⟩
      show _ ∉ Q
      rw [key]
      exact hb
  exact ⟨IsLocalization.ringEquivOfRingEquiv ((projX P hP).presheaf.stalk x)
    (locQ (chartIdeal P p) y) e H⟩
end ReciprocityTheory.AnForm.R
