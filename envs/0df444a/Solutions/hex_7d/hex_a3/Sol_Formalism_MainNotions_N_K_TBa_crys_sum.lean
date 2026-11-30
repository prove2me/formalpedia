-- Prove2me | solution 1 for Formalism.MainNotions.N.K.TBa.crys_sum
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-28T11:10:13.348655+00:00
-- url     : https://prove2.me/submissions/75cb14d1-29b5-496d-aeb0-2a486f978693

import Definitions.hex_95.hex_eb.Def_Formalism_SharpRestriction_LevelLetterCocycles_DecompositionData
import Definitions.hex_47.hex_00.Def_Formalism_AdmissibleDesigns_TensSubsingleton
import Theorems.hex_bd.hex_0d.Thm_Formalism_MainNotions_N_K_TBa_tens_subsingleton
import Theorems.hex_85.hex_05.Thm_Formalism_MainNotions_N_K_TBa_jump_of_mult
import Theorems.hex_5d.hex_62.Thm_Formalism_MainNotions_N_K_TBa_mult_pos
import Theorems.hex_c8.hex_29.Thm_Formalism_MainNotions_N_K_TBa_consZ_inj
import Theorems.hex_46.hex_b0.Thm_Formalism_MainNotions_N_K_TBa_proj_consV
import Theorems.hex_59.hex_60.Thm_Formalism_MainNotions_N_K_TBa_range_consZ
import Theorems.hex_4d.hex_5b.Thm_Formalism_MainNotions_N_K_TBa_fd_of_crys

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Classical
open Formalism Formalism.MainNotions Formalism.MainNotions.N Formalism.MainNotions.N.K Formalism.MainNotions.N.K.TBa
open Module Formalism.WeaklyAdmissibleFiltrations Formalism.MainNotions Formalism.MainNotions.N TensorProduct
variable {G : Type} [Group G] [TopologicalSpace G] {Qp K₀ K : Type} [Field Qp] [Field K₀] [Field K]
    [Algebra Qp K₀] [Algebra Qp K] [Algebra K₀ K] [IsScalarTower Qp K₀ K]
    {B BdR : Type} [CommRing B] [CommRing BdR] [Algebra Qp B] [Algebra K₀ B] [IsScalarTower Qp K₀ B]
    [Algebra Qp BdR] [Algebra K₀ BdR] [Algebra K BdR] [IsScalarTower Qp K BdR]
    [IsScalarTower K₀ K BdR] [IsScalarTower Qp K₀ BdR]
    (PD : PeriodData G Qp K₀ K B BdR)
    {LL : Type} [Field LL] [Algebra Qp LL] [TopologicalSpace LL] [IsTopologicalRing LL]
    {O : Type} [CommRing O] [Algebra O LL]
variable {ι : Type} {k : ℕ} (Ms : ι → G →* Matrix (Fin k) (Fin k) LL)
  (hF : TruncatedSeriesCountingIdentities.FontaineAt PD LL O)
variable (hMc : ∀ x, Continuous (Ms x)) (hMs : ∀ x, IsCrys PD (matRep (Ms x)))
include hF hMc hMs
namespace Formalism.MainNotions.N.K.TBa
theorem _root_.solution : ∀ (m : ℕ) (xs : Fin m → ι), IsCrys PD (sumRep Ms xs) ∧
    ∀ τ a, IsJumpV PD (sumRep Ms xs) τ a → ∃ x, IsJumpV PD (matRep (Ms x)) τ a := by
  intro m
  induction m with
  | zero =>
    intro xs
    haveI hsub1 : Subsingleton ((Fin 0 → Fin k → LL) ⊗[Qp] BdR) :=
      ⟨fun x y => by rw [tens_subsingleton x, tens_subsingleton y]⟩
    haveI hsub2 : Subsingleton ((Fin 0 → Fin k → LL) ⊗[Qp] B) :=
      ⟨fun x y => by rw [tens_subsingleton x, tens_subsingleton y]⟩
    refine ⟨?_, fun τ a hj => absurd (Subsingleton.elim _ _) hj⟩
    unfold IsCrys
    have h1 : Module.finrank LL (Fin 0 → Fin k → LL) = 0 := Module.finrank_zero_of_subsingleton
    have h2 : Module.finrank LL ↥(Dcris PD (sumRep Ms xs)) = 0 := Module.finrank_zero_of_subsingleton
    rw [h1, h2, mul_zero]
  | succ m ih =>
    intro xs
    obtain ⟨ht1, ht2⟩ := ih (fun a => xs a.succ)
    have eqι : ∀ (g : G) (x : Fin m → Fin k → LL), consZ (LL := LL) (W := Fin k → LL) m ((sumG (Qp := Qp) (O := O) Ms hMc (fun a : Fin m => xs a.succ)).ρ g x) =
        (sumG (Qp := Qp) (O := O) Ms hMc xs).ρ g (consZ (LL := LL) (W := Fin k → LL) m x) := by
      intro g x
      funext a
      refine Fin.cases ?_ (fun j => ?_) a
      · show (Fin.cons 0 (fun a : Fin m => (Ms (xs a.succ) g).mulVec (x a)) : Fin (m + 1) → Fin k → LL) 0 =
            (Ms (xs 0) g).mulVec ((Fin.cons 0 x : Fin (m + 1) → Fin k → LL) 0)
        rw [Fin.cons_zero, Fin.cons_zero, Matrix.mulVec_zero]
      · show (Fin.cons 0 (fun a : Fin m => (Ms (xs a.succ) g).mulVec (x a)) : Fin (m + 1) → Fin k → LL) j.succ =
            (Ms (xs j.succ) g).mulVec ((Fin.cons 0 x : Fin (m + 1) → Fin k → LL) j.succ)
        rw [Fin.cons_succ, Fin.cons_succ]
    have eqπ : ∀ (g : G) (x : Fin (m + 1) → Fin k → LL), LinearMap.proj (R := LL) (φ := fun _ : Fin (m + 1) => Fin k → LL) 0
        ((sumG (Qp := Qp) (O := O) Ms hMc xs).ρ g x) = (matG (Qp := Qp) (O := O) Ms hMc (xs 0)).ρ g (LinearMap.proj (R := LL) (φ := fun _ : Fin (m + 1) => Fin k → LL) 0 x) := fun g x => rfl
    have hsurj : Function.Surjective (LinearMap.proj (R := LL) (φ := fun _ : Fin (m + 1) => Fin k → LL) 0) :=
      fun v => ⟨consV (LL := LL) m v, proj_consV m v⟩
    have hsplit : ∃ s : (Fin k → LL) →ₗ[LL] (Fin (m + 1) → Fin k → LL),
        (∀ (g : G) (x : Fin k → LL), s ((matG (Qp := Qp) (O := O) Ms hMc (xs 0)).ρ g x) = (sumG (Qp := Qp) (O := O) Ms hMc xs).ρ g (s x)) ∧
        ∀ x, LinearMap.proj (R := LL) (φ := fun _ : Fin (m + 1) => Fin k → LL) 0 (s x) = x := by
      refine ⟨consV (LL := LL) m, fun g x => ?_, proj_consV m⟩
      funext a
      refine Fin.cases ?_ (fun j => ?_) a
      · show (Fin.cons ((Ms (xs 0) g).mulVec x) 0 : Fin (m + 1) → Fin k → LL) 0 =
            (Ms (xs 0) g).mulVec ((Fin.cons x 0 : Fin (m + 1) → Fin k → LL) 0)
        rw [Fin.cons_zero, Fin.cons_zero]
      · show (Fin.cons ((Ms (xs 0) g).mulVec x) 0 : Fin (m + 1) → Fin k → LL) j.succ =
            (Ms (xs j.succ) g).mulVec ((Fin.cons x 0 : Fin (m + 1) → Fin k → LL) j.succ)
        rw [Fin.cons_succ, Fin.cons_succ, Pi.zero_apply, Matrix.mulVec_zero]
    obtain ⟨hF1, hF2⟩ := hF.1 (sumG (Qp := Qp) (O := O) Ms hMc (fun a : Fin m => xs a.succ)) (sumG (Qp := Qp) (O := O) Ms hMc xs) (matG (Qp := Qp) (O := O) Ms hMc (xs 0))
      (consZ (LL := LL) m) (LinearMap.proj (R := LL) (φ := fun _ : Fin (m + 1) => Fin k → LL) 0) eqι eqπ (consZ_inj m) hsurj (range_consZ m)
    have hcrys : IsCrys PD (sumRep Ms xs) := hF2 hsplit ht1 (hMs (xs 0))
    refine ⟨hcrys, fun τ a hj => ?_⟩
    obtain ⟨_, _, hmult⟩ := hF1 hcrys
    haveI : FiniteDimensional LL ↥(DdR PD (sumRep Ms xs)) := fd_of_crys PD hF (sumG (Qp := Qp) (O := O) Ms hMc xs) hcrys
    have hpos := mult_pos PD (sumRep Ms xs) τ a hj
    have hm : multV PD (sumRep Ms xs) τ a =
        multV PD (sumRep Ms (fun a : Fin m => xs a.succ)) τ a + multV PD (matRep (Ms (xs 0))) τ a := hmult τ a
    rw [hm] at hpos
    by_cases h0 : multV PD (sumRep Ms (fun a : Fin m => xs a.succ)) τ a = 0
    · rw [h0, zero_add] at hpos
      exact ⟨xs 0, jump_of_mult PD _ τ a hpos.ne'⟩
    · exact ht2 τ a (jump_of_mult PD _ τ a h0)
end Formalism.MainNotions.N.K.TBa
