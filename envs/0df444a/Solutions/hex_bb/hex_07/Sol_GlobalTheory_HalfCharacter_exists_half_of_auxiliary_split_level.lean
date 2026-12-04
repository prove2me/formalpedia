-- Prove2me | solution 1 for GlobalTheory.HalfCharacter.exists_half_of_auxiliary_split_level
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-03T21:05:30.387326+00:00
-- url     : https://prove2.me/submissions/11828db3-a13d-4b55-af4b-2d33580559c0

import Mathlib
import Definitions.hex_3c.hex_30.Def_Development_AbelianVarietyTheory_BlockTheory_NonGaloisCusps_RationalRayLevels
import Definitions.hex_be.hex_68.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsHalfOfBasePins
import Definitions.hex_37.hex_6b.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsHalfOfAuxiliarySplitLevel
import Theorems.hex_26.hex_b0.Thm_GlobalTheory_HeckeTate_IsUnimod_ext


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.FD Formalism.BasicNotions Formalism.MainNotions Formalism.BasicNotions.TH Formalism.L2.Theta Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.L2.Pj Formalism.MainNotions.StandardLattice Formalism.L2.DIV Formalism.IndefR Formalism.IndefR.Links Formalism.IndefR.Datum Formalism.IndefR.FWT GlobalTheory.CoverRead
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.HalfCharacter
namespace GlobalTheory.HalfCharacter
theorem _root_.solution : ∀ (D : D7) (T : CoreJ D), LawsJ T → ∀ pd : ℕ, GlobalTheory.IndefiniteRowSideFullHecke.RationalRayLevels.IsAuxiliarySplitSquarefreeLevel D T.Q.l.M pd →
  ∃ I : Ideal (𝓞 D.host.E), I = Ideal.span {x | x ∈ I ∧ x ∈ Algebra.adjoin ℤ {T.Q.H.w0}} ∧
    I * I.map (T.Q.H.bar : 𝓞 D.host.E →+* 𝓞 D.host.E) = Ideal.span {(pd : 𝓞 D.host.E)} ∧
    I ⊔ I.map (T.Q.H.bar : 𝓞 D.host.E →+* 𝓞 D.host.E) = ⊤ := by
  intro D T hJ pd haux
  obtain ⟨hodd, -, hjac, -, -⟩ := haux
  have hH : T.Q.PinHost := hJ.toLawsM.pins.1
  have hw : T.Q.H.w0 = w0E D := by
    have h1 := T.Q.H.two_weight_eq_one_add_root
    have h3 : T.Q.H.rt = rtE D := RingOfIntegers.ext hH.2.1
    rw [h3, ← two_w0E D] at h1
    exact mul_left_cancel₀ two_ne_zero h1
  have hb : (T.Q.H.bar : 𝓞 D.host.E →+* 𝓞 D.host.E) = bH D :=
    RingHom.ext fun a => RingOfIntegers.ext (T.Q.H.bar_eq a)
  have hsp : ∀ p ∈ pd.primeFactorsList, SplitOK D p := by
    intro p hp
    have hpr := Nat.prime_of_mem_primeFactorsList hp
    have hdvd := Nat.dvd_of_mem_primeFactorsList hp
    refine ⟨hpr, ?_, hjac p hpr hdvd⟩
    rintro rfl
    exact (Nat.not_even_iff_odd.2 hodd) (even_iff_two_dvd.2 hdvd)
  have hpd0 : pd ≠ 0 := hodd.pos.ne'
  refine ⟨MbOf D pd.primeFactorsList, ?_, ?_, ?_⟩
  · rw [hw]; exact MbOf_fromK D _
  · rw [hb]
    have h := MbProd_of D pd.primeFactorsList hsp
    unfold MbProdLaw at h
    rw [h, Nat.prod_primeFactorsList hpd0]
  · rw [hb]; exact MbCop_of D _ hsp
end GlobalTheory.HalfCharacter
