-- Prove2me | solution 1 for GlobalTheory.ThetaSignLat.semichar_value
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-04T09:15:59.512359+00:00
-- url     : https://prove2.me/submissions/96dcf47e-1d4a-4ade-acd1-c7c52f70e27b

import Mathlib
import Definitions.hex_7f.hex_ca.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TorusHermitianFormScaledCoordinateEq
import Definitions.hex_6c.hex_f8.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_IdealPeriodLatticeOfCurveDatum
import Definitions.hex_bd.hex_43.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_ExistsSemicharacterCompletedSelfDualLattice
import Definitions.hex_76.hex_f7.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RationalPointFinitePartIsotropicPairing
import Definitions.hex_1c.hex_61.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsSelfDualLatticeSemicharacterVacuumStatement
import Definitions.hex_14.hex_6b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_StdCharFiniteAdeleRationalEqExpTraceStatement
import Definitions.hex_b4.hex_16.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CmTraceEqAddStarStatement
import Definitions.hex_5e.hex_25.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RationalHomHermitianTraceFormSelfEqFrameNormSumStatement
import Definitions.hex_b2.hex_55.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LatticePointSignEqThetaLawSemicharacter
import Theorems.hex_e4.hex_cf.Thm_Formalism_BasicNotions_D7_NuFull_rank
import Theorems.hex_38.hex_f6.Thm_ReciprocityTheory_L2DbarEstimates_Y_b
import Theorems.hex_73.hex_b6.Thm_GlobalTheory_FockCompare_RealChart_adele_tensor_ext
import Theorems.hex_93.hex_23.Thm_GlobalTheory_SemiChar_latO_inf
import Theorems.hex_67.hex_fa.Thm_GlobalTheory_SemiChar_latO_mul_int
import Theorems.hex_1e.hex_02.Thm_GlobalTheory_SemiChar_map_mul_add
import Theorems.hex_95.hex_1e.Thm_GlobalTheory_T_homSymplecticHalfForm_algebraic_laws_continuous
import Theorems.hex_fc.hex_9f.Thm_GlobalTheory_T_self_dual_lattice_pairing_dual

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR.Datum Formalism.IndefR.Links
open IsDedekindDomain NumberField Matrix MvPolynomial
open GlobalTheory.SignedHC GlobalTheory.ChiGrid Formalism.L2.DIV Formalism.L2.Ker GlobalTheory.FunObj
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open scoped TensorProduct
noncomputable section
open GlobalTheory GlobalTheory.ThetaSignLat
variable {D : D7}

theorem solution : ∀ {D : D7} (ψ : AddChar (AF D.host.F) ℂ) (S T : HSp D) (ΛS : Submodule (𝓞 D.host.E) (Fin S.rank → D.host.E)) (ΛT : Submodule (𝓞 D.host.E) (Fin T.rank → D.host.E)), IsStdChar D ψ (-1) → IsSelfDualC S ΛS → IsSelfDualC T ΛT → ∀ b : 𝓞 D.host.E, (b : D.host.E) + star (b : D.host.E) = 1 → ∃ χ : WO S T → ℂ, IsLatVac (heisO ψ S T) (latO S T (ΛS : Set (Fin S.rank → D.host.E)) (ΛT : Set (Fin T.rank → D.host.E)) fun _ => True) χ ∧ ∀ l ∈ latO S T (ΛS : Set (Fin S.rank → D.host.E)) (ΛT : Set (Fin T.rank → D.host.E)) (fun _ => True), χ l = ψ (symplOH S T (l.map fun z => incA D (b : D.host.E) * z) l) := by
  have exists_abstract_value {G R : Type} [AddCommGroup G] [AddCommGroup R] (ψ : AddChar R ℂ) (hψ : ∀ r, ‖ψ r‖ ≤ 1)
      (B : G → G → R) (hl : ∀ x y z, B (x + y) z = B x z + B y z) (hr : ∀ x y z, B x (y + z) = B x y + B x z)
      (ha : ∀ x, B x x = 0) (L : AddSubgroup G) (K : G → Prop) (K0 : K 0) (Ksub : ∀ x y, K x → K y → K (x - y))
      (hKL : ∀ l ∈ L, K l → l = 0) (hB : ∀ x, K x → ∀ l ∈ L, B x l = 0)
      (h2 : ∀ a ∈ L, ∀ u ∈ L, ψ (B a u + B a u) = 1)
      (p q : G → G) (padd : ∀ x y, p (x + y) = p x + p y) (pq : ∀ x, p x + q x = x)
      (adj : ∀ x y, B (p x) y = B x (q y)) (pL : ∀ l ∈ L, p l ∈ L) :
      ∃ χ : G → ℂ, (∀ x, (¬ ∃ l ∈ L, K (x - l)) → χ x = 0) ∧ (∀ x, ‖χ x‖ ≤ 1) ∧ χ 0 = 1 ∧
        (∀ x y, K y → χ (x + y) = χ x) ∧ (∀ u ∈ L, ∀ x, ψ (B x (2 • u)) * χ (x + 2 • u) = χ x) ∧
        (∀ u ∈ L, B (p u) u = 0 → ∀ x, ψ (B x u) * χ (x + u) = χ x) ∧
        ∀ l ∈ L, χ l = ψ (B (p l) l) := by
    classical
    have Kadd : ∀ x y, K x → K y → K (x + y) := fun x y hx hy => by
      have := Ksub x (0 - y) hx (Ksub 0 y K0 hy)
      rwa [zero_sub, sub_neg_eq_add] at this
    have skew : ∀ x y, B x y + B y x = 0 := fun x y => by
      have := ha (x + y)
      rwa [hl, hr, hr, ha, ha, zero_add, add_zero] at this
    let χ : G → ℂ := fun x => if h : ∃ l ∈ L, K (x - l) then ψ (B (p h.choose) h.choose) else 0
    have hn : ∀ x, (¬ ∃ l ∈ L, K (x - l)) → χ x = 0 := fun x h => dif_neg h
    have hy : ∀ x, ∀ l ∈ L, K (x - l) → χ x = ψ (B (p l) l) := fun x l hl' hk => by
      have h : ∃ l ∈ L, K (x - l) := ⟨l, hl', hk⟩
      have e : h.choose = l := by
        have h1 := Ksub _ _ hk h.choose_spec.2
        rw [sub_sub_sub_cancel_left] at h1
        exact sub_eq_zero.1 (hKL _ (L.sub_mem h.choose_spec.1 hl') h1)
      show dite _ _ _ = _
      rw [dif_pos h, e]
    have gen : ∀ u ∈ L, (∀ l ∈ L, ψ (B l u) * ψ (B (p (l + u)) (l + u)) = ψ (B (p l) l)) →
        ∀ x, ψ (B x u) * χ (x + u) = χ x := fun u hu H x => by
      by_cases h : ∃ l ∈ L, K (x - l)
      · obtain ⟨l, hl', hk⟩ := h
        have e : B x u = B l u := by
          have := hl (x - l) l u
          rwa [sub_add_cancel, hB _ hk u hu, zero_add] at this
        rw [hy x l hl' hk, hy (x + u) (l + u) (L.add_mem hl' hu) (by rwa [add_sub_add_right_eq_sub]), e, H l hl']
      · rw [hn x h, hn (x + u), mul_zero]
        rintro ⟨l, hl', hk⟩
        exact h ⟨l - u, L.sub_mem hl' hu, by rwa [← sub_add, sub_add_eq_add_sub]⟩
    refine ⟨χ, hn, fun x => ?_, ?_, fun x y hk => ?_, fun u hu => ?_, fun u hu h0 => ?_,
      fun l hl' => hy l l hl' (by rwa [sub_self])⟩
    · by_cases h : ∃ l ∈ L, K (x - l)
      · obtain ⟨l, hl', hk⟩ := h
        rw [hy x l hl' hk]; exact hψ _
      · rw [hn x h]; simp
    · rw [hy 0 0 L.zero_mem (by rwa [sub_zero])]
      have : B (p 0) 0 = 0 := by
        have := hr (p 0) 0 0
        rw [add_zero] at this
        exact left_eq_add.1 this
      rw [this, AddChar.map_zero_eq_one]
    · by_cases h : ∃ l ∈ L, K (x - l)
      · obtain ⟨l, hl', hk⟩ := h
        rw [hy x l hl' hk, hy (x + y) l hl' (by rw [← sub_add_eq_add_sub]; exact Kadd _ _ hk ‹_›)]
      · rw [hn x h, hn (x + y)]
        rintro ⟨l, hl', hk'⟩
        refine h ⟨l, hl', ?_⟩
        have := Ksub _ _ hk' hk
        rwa [show x + y - l - y = x - l by abel] at this
    · refine gen _ (L.nsmul_mem hu 2) fun l hl' => ?_
      have e : B (p (l + 2 • u)) (l + 2 • u) = B (p l) l + (B (p l) u + B (p l) u) +
          (B (p u) (l + 2 • u) + B (p u) (l + 2 • u)) := by
        conv_lhs => rw [padd, hl, hr, two_nsmul, hr, padd, hl]
        rw [two_nsmul]
      rw [e, two_nsmul, hr, h2 l hl' u hu, one_mul, AddChar.map_add_eq_mul, AddChar.map_add_eq_mul,
        h2 _ (pL l hl') u hu, h2 _ (pL u hu) _ (L.add_mem hl' (L.add_mem hu hu)), mul_one, mul_one]
    · refine gen _ hu fun l hl' => ?_
      have e : B l u + B (p (l + u)) (l + u) = B (p l) l + (B (p l) u + B (p l) u) := by
        have e1 : B l u = B (p l) u + B (q l) u := by rw [← hl, pq]
        have e2 := skew u (q l)
        rw [padd, hl, hr, hr, h0, adj u l, e1]
        rw [← sub_eq_zero]
        refine Eq.trans ?_ e2
        abel
      rw [← AddChar.map_add_eq_mul, e, AddChar.map_add_eq_mul, h2 _ (pL l hl') u hu, mul_one]
  intro D ψ S T ΛS ΛT hψ hS hT b hb
  have hinf := GlobalTheory.SemiChar.latO_inf S T (ΛS : Set (Fin S.rank → D.host.E)) (ΛT : Set (Fin T.rank → D.host.E)) fun _ => True
  obtain ⟨f1, f2, f3, f4, -, -, f7, f8, f9⟩ := GlobalTheory.T.homSymplecticHalfForm_algebraic_laws_continuous D S T
  have g := (GlobalTheory.T.self_dual_lattice_pairing_dual D ψ S T ΛS ΛT hψ hS hT).1
  obtain ⟨χ, -, -, -, -, c5, c6, c7⟩ := exists_abstract_value ψ (fun r => (hψ.1.2.1 r).le) (symplOH S T) f1 f2 f3
    (latO S T (ΛS : Set (Fin S.rank → D.host.E)) (ΛT : Set (Fin T.rank → D.host.E)) fun _ => True)
    (fun x => x.map (finPart D) = 0) (by funext i j; exact (finPart D).map_zero)
    (fun x y hx hy => by
      funext i j
      have h1 : finPart D (x i j) = 0 := congrFun (congrFun hx i) j
      have h2 : finPart D (y i j) = 0 := congrFun (congrFun hy i) j
      show finPart D (x i j - y i j) = 0
      rw [RingHom.map_sub, h1, h2, sub_zero])
    (fun l hl hk => by
      funext i j
      exact GlobalTheory.FockCompare.RealChart.adele_tensor_ext (l i j) (congrFun (congrFun (hinf l hl) i) j)
        (congrFun (congrFun hk i) j))
    (fun x hx l hl => f9 x l hx (hinf l hl))
    (fun a ha u hu => by rw [f4]; exact (g a (hinf a ha)).1 ha u hu)
    (fun x => x.map fun z => incA D (b : D.host.E) * z) (fun x => x.map fun z => cA D (incA D (b : D.host.E)) * z)
    (GlobalTheory.SemiChar.map_mul_add _)
    (fun x => by
      funext i j
      show incA D (b : D.host.E) * x i j + incA D (star (b : D.host.E)) * x i j = x i j
      rw [← add_mul, ← RingHom.map_add, hb, RingHom.map_one, one_mul])
    (f7 _) (GlobalTheory.SemiChar.latO_mul_int S T _ _ _ b)
  refine ⟨χ, ⟨fun u hu => ?_, fun e he u hu hh => ?_⟩, c7⟩
  · funext x; exact c5 u hu x
  · funext x; exact c6 u hu (f8 e _ u he.2.1 hh) x
