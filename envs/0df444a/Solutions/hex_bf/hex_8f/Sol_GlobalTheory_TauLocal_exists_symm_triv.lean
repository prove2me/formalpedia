-- Prove2me | solution 1 for GlobalTheory.TauLocal.exists_symm_triv
-- status  : ACCEPTED   (prove)
-- author  : @garyholm
-- created : 2026-12-16T16:39:27.487927+00:00
-- url     : https://prove2.me/submissions/dd7fa97b-e814-4fbc-bae5-7f05ac61dd53

import Mathlib
import Definitions.hex_92.hex_93.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ExistsUnifOfIsMumfordOf
import Definitions.hex_6e.hex_57.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_CubeVal
import Definitions.hex_1f.hex_2e.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_DiscreteValuationRings_PullUUnitsCompatGeneric
import Definitions.hex_ff.hex_a9.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_DiscreteValuationRings_LBLocalC
import Definitions.hex_28.hex_cf.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsTauLattice
import Theorems.hex_be.hex_24.Thm_GlobalTheory_CubeFace_face
import Theorems.hex_38.hex_f6.Thm_ReciprocityTheory_L2DbarEstimates_Y_b

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open scoped CategoryTheory.Obj
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory GlobalTheory.TauLocal
variable {X U : Type} [AddCommGroup X] [CommGroup U]
theorem _root_.solution [Module.Free ℤ X] (θ : X → X → X → U) (face : ∀ x y, θ 0 x y = 1)
    (s01 : ∀ x y z, θ x y z = θ y x z) (s12 : ∀ x y z, θ x y z = θ x z y)
    (coc : ∀ x x' x'' y, θ (x + x') x'' y * θ x x' y = θ x (x' + x'') y * θ x' x'' y) :
    ∃ mu : X → X → U, (∀ a b, mu a b = mu b a) ∧ ∀ a a' b, mu (a + a') b * θ a a' b = mu a b * mu a' b := by
  classical
  let b := Module.Free.chooseBasis ℤ X
  have EX : ∀ (θ : X → X → U), (∀ a, θ 0 a = 1) → (∀ a c, θ a c = θ c a) →
      (∀ a a' a'', θ (a + a') a'' * θ a a' = θ a (a' + a'') * θ a' a'') →
      ∀ (m : Module.Free.ChooseBasisIndex ℤ X → U), ∃ F : X → U,
        (∀ a a', F (a + a') * θ a a' = F a * F a') ∧ ∀ i, F (b i) = m i := by
    intro θ h0 hs hc m
    let f : X → X → U := fun x y => (θ x y)⁻¹
    have hsym : ∀ a b, f a b = f b a := fun a b => by simp only [f, hs a b]
    have hcoc : ∀ a b c, f (a + b) c * f a b = f a (b + c) * f b c := by
      intro a b c
      simp only [f]
      rw [← mul_inv, ← mul_inv, hc a b c]
    have h0 : ∀ x, f 0 x = f 0 0 := by
      intro x
      have := hcoc 0 0 x
      simp only [zero_add] at this
      exact (mul_left_cancel this).symm
    let E := {p : U × X // True}
    letI : Mul E := ⟨fun p q => ⟨(p.1.1 * q.1.1 * f p.1.2 q.1.2, p.1.2 + q.1.2), trivial⟩⟩
    letI : One E := ⟨⟨((f 0 0)⁻¹, 0), trivial⟩⟩
    letI : Inv E := ⟨fun p => ⟨((p.1.1)⁻¹ * (f p.1.2 (-p.1.2))⁻¹ * (f 0 0)⁻¹, -p.1.2), trivial⟩⟩
    have hext : ∀ p q : E, p.1.1 = q.1.1 → p.1.2 = q.1.2 → p = q :=
      fun p q h1 h2 => Subtype.ext (Prod.ext h1 h2)
    have assoc : ∀ p q r : E, p * q * r = p * (q * r) := by
      intro p q r
      apply hext
      · show p.1.1 * q.1.1 * f p.1.2 q.1.2 * r.1.1 * f (p.1.2 + q.1.2) r.1.2
          = p.1.1 * (q.1.1 * r.1.1 * f q.1.2 r.1.2) * f p.1.2 (q.1.2 + r.1.2)
        have hc := hcoc p.1.2 q.1.2 r.1.2
        calc p.1.1 * q.1.1 * f p.1.2 q.1.2 * r.1.1 * f (p.1.2 + q.1.2) r.1.2
            = p.1.1 * q.1.1 * r.1.1 * (f (p.1.2 + q.1.2) r.1.2 * f p.1.2 q.1.2) := by ac_rfl
          _ = p.1.1 * q.1.1 * r.1.1 * (f p.1.2 (q.1.2 + r.1.2) * f q.1.2 r.1.2) := by rw [hc]
          _ = _ := by ac_rfl
      · show p.1.2 + q.1.2 + r.1.2 = p.1.2 + (q.1.2 + r.1.2)
        exact add_assoc _ _ _
    have one_mul' : ∀ p : E, 1 * p = p := by
      intro p
      apply hext
      · show (f 0 0)⁻¹ * p.1.1 * f 0 p.1.2 = p.1.1
        rw [h0 p.1.2, mul_comm (f 0 0)⁻¹, inv_mul_cancel_right]
      · show 0 + p.1.2 = p.1.2
        exact zero_add _
    have inv_mul' : ∀ p : E, p⁻¹ * p = 1 := by
      intro p
      apply hext
      · show (p.1.1)⁻¹ * (f p.1.2 (-p.1.2))⁻¹ * (f 0 0)⁻¹ * p.1.1 * f (-p.1.2) p.1.2 = (f 0 0)⁻¹
        rw [hsym (-p.1.2) p.1.2]
        calc (p.1.1)⁻¹ * (f p.1.2 (-p.1.2))⁻¹ * (f 0 0)⁻¹ * p.1.1 * f p.1.2 (-p.1.2)
            = (f 0 0)⁻¹ * ((p.1.1)⁻¹ * p.1.1) * ((f p.1.2 (-p.1.2))⁻¹ * f p.1.2 (-p.1.2)) := by ac_rfl
          _ = (f 0 0)⁻¹ := by simp
      · show -p.1.2 + p.1.2 = 0
        exact neg_add_cancel _
    have comm : ∀ p q : E, p * q = q * p := by
      intro p q
      apply hext
      · show p.1.1 * q.1.1 * f p.1.2 q.1.2 = q.1.1 * p.1.1 * f q.1.2 p.1.2
        rw [hsym p.1.2 q.1.2, mul_comm p.1.1]
      · show p.1.2 + q.1.2 = q.1.2 + p.1.2
        exact add_comm _ _
    letI G : CommGroup E := { Group.ofLeftAxioms assoc one_mul' inv_mul' with mul_comm := comm }
    let s : X →ₗ[ℤ] Additive E := b.constr ℤ (fun i => Additive.ofMul (⟨(m i, b i), trivial⟩ : E))
    let π : Additive E →+ X := AddMonoidHom.mk' (fun e => (Additive.toMul e).1.2) (fun _ _ => rfl)
    have hπs : π.toIntLinearMap ∘ₗ s = LinearMap.id := by
      apply b.ext
      intro i
      simp only [LinearMap.comp_apply, s, Module.Basis.constr_basis, LinearMap.id_apply]
      rfl
    have hπs' : ∀ x, (Additive.toMul (s x)).1.2 = x := fun x => LinearMap.congr_fun hπs x
    refine ⟨fun x => (Additive.toMul (s x)).1.1, ?_, ?_⟩
    · intro a c
      have hadd : Additive.toMul (s (a + c)) = Additive.toMul (s a) * Additive.toMul (s c) := by
        rw [map_add]; rfl
      have h1 : (Additive.toMul (s (a + c))).1.1
          = (Additive.toMul (s a)).1.1 * (Additive.toMul (s c)).1.1 * f a c := by
        rw [hadd]
        show (Additive.toMul (s a)).1.1 * (Additive.toMul (s c)).1.1
            * f (Additive.toMul (s a)).1.2 (Additive.toMul (s c)).1.2 = _
        rw [hπs' a, hπs' c]
      simp only
      rw [h1]
      simp only [f, inv_mul_cancel_right]
    · intro i
      simp only [s, Module.Basis.constr_basis]
      rfl
  have UN : ∀ (θ : X → X → U) (f f' : X → U), (∀ a a', f (a + a') * θ a a' = f a * f a') →
      (∀ a a', f' (a + a') * θ a a' = f' a * f' a') → (∀ i, f (b i) = f' (b i)) → f = f' := by
    intro θ f f' hf hf' h
    let g : X → U := fun a => f a * (f' a)⁻¹
    have hg : ∀ a a', g (a + a') = g a * g a' := by
      intro a a'
      have e1 : f (a + a') = f a * f a' * (θ a a')⁻¹ := eq_mul_inv_of_mul_eq (hf a a')
      have e2 : f' (a + a') = f' a * f' a' * (θ a a')⁻¹ := eq_mul_inv_of_mul_eq (hf' a a')
      simp only [g]
      rw [e1, e2]
      apply Additive.ofMul.injective
      simp only [ofMul_mul, ofMul_inv]
      abel
    let G : X →+ Additive U := AddMonoidHom.mk' (fun a => Additive.ofMul (g a)) (fun a a' => by
      simp only [hg, ofMul_mul])
    have hG : G.toIntLinearMap = 0 := by
      apply b.ext
      intro i
      show Additive.ofMul (g (b i)) = 0
      simp only [g, h i, mul_inv_cancel, ofMul_one]
    funext a
    have := LinearMap.congr_fun hG a
    have h3 : g a = 1 := Additive.ofMul.injective this
    exact mul_inv_eq_one.mp h3
  have cbc : ∀ x x' y y' : X,
      θ (x + x') y y' * θ x x' y' * θ x x' y = θ x x' (y + y') * θ x y y' * θ x' y y' := by
    intro x x' y y'
    have h1 := coc x x' y y'
    have h2 := coc x' y y' x
    rw [s12 (x' + y) y' x, s01 (x' + y) x y', s12 x' y x, s01 x' x y, s12 x' (y + y') x,
      s01 x' x (y + y'), s12 y y' x, s01 y x y'] at h2
    calc θ (x + x') y y' * θ x x' y' * θ x x' y = θ x (x' + y) y' * θ x' y y' * θ x x' y := by rw [h1]
      _ = (θ x (x' + y) y' * θ x x' y) * θ x' y y' := by ac_rfl
      _ = θ x x' (y + y') * θ x y y' * θ x' y y' := by rw [h2]
  have perm : ∀ x y z : X, θ y z x = θ x y z := by
    intro x y z; rw [s12 y z x, s01 y x z]
  choose mm hmm using fun j => EX (fun a a' => θ a a' (b j)) (fun a => face a _)
    (fun a c => s01 a c _) (fun a a' a'' => coc a a' a'' _) (fun _ => 1)
  choose F hF using fun y => EX (fun a a' => θ a a' y) (fun a => face a y)
    (fun a c => s01 a c y) (fun a a' a'' => coc a a' a'' y) (fun i => mm i y)
  have lawB : ∀ y y' a, F (y + y') a * θ a y y' = F y a * F y' a := by
    intro y y'
    have := UN (fun a a' => θ a a' y * θ a a' y') (fun a => F (y + y') a * θ a y y')
      (fun a => F y a * F y' a) ?_ ?_ ?_
    · intro a; exact congrFun this a
    · intro a a'
      have e := (hF (y + y')).1 a a'
      have c := cbc a a' y y'
      calc F (y + y') (a + a') * θ (a + a') y y' * (θ a a' y * θ a a' y')
          = F (y + y') (a + a') * (θ (a + a') y y' * θ a a' y' * θ a a' y) := by ac_rfl
        _ = F (y + y') (a + a') * (θ a a' (y + y') * θ a y y' * θ a' y y') := by rw [c]
        _ = (F (y + y') (a + a') * θ a a' (y + y')) * (θ a y y' * θ a' y y') := by ac_rfl
        _ = _ := by rw [e]; ac_rfl
    · intro a a'
      have e1 := (hF y).1 a a'
      have e2 := (hF y').1 a a'
      calc F y (a + a') * F y' (a + a') * (θ a a' y * θ a a' y')
          = (F y (a + a') * θ a a' y) * (F y' (a + a') * θ a a' y') := by ac_rfl
        _ = _ := by rw [e1, e2]; ac_rfl
    · intro i
      show F (y + y') (b i) * θ (b i) y y' = F y (b i) * F y' (b i)
      rw [(hF _).2, (hF _).2, (hF _).2, ← perm]
      exact (hmm i).1 y y'
  have hbase : ∀ j a, F (b j) a = mm j a := by
    intro j
    have := UN (fun a a' => θ a a' (b j)) (F (b j)) (mm j) (hF (b j)).1 (hmm j).1 ?_
    · intro a; exact congrFun this a
    · intro i
      rw [(hF _).2, (hmm _).2, (hmm _).2]
  refine ⟨fun a y => F y a, ?_, ?_⟩
  · intro a y
    have := UN (fun c c' => θ c c' a) (fun c => F c a) (fun c => F a c) ?_ (hF a).1 ?_
    · exact congrFun this y
    · intro c c'
      show F (c + c') a * θ c c' a = F c a * F c' a
      rw [perm]
      exact lawB c c' a
    · intro j
      show F (b j) a = F a (b j)
      rw [hbase, (hF a).2]
  · intro a a' y
    exact (hF y).1 a a'
