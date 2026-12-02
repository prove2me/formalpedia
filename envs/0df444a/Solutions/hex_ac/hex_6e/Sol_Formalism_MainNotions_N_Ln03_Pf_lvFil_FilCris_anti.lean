-- Prove2me | solution 1 for Formalism.MainNotions.N.Ln03.Pf.lvFil_FilCris_anti
-- status  : ACCEPTED   (prove)
-- author  : @martelus trismortuus
-- created : 2026-12-02T02:17:26.135086+00:00
-- url     : https://prove2.me/submissions/bfc76ee6-3abc-4921-b2de-9a6807f9accb

import Definitions.hex_a6.hex_50.Def_Formalism_SharpRestriction_LevelLetterCocycles_FinalLevelsOf
import Definitions.hex_64.hex_58.Def_Formalism_SharpRestriction_LevelLetterCocycles_LevelKernelDetection_PfLvFil
import Mathlib.Tactic
set_option maxHeartbeats 1000000

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.N Formalism.MainNotions.N.Ln03 Formalism.MainNotions.N.Ln03.Pf
open Formalism.WeaklyAdmissibleFiltrations Formalism.BasicNotions Formalism.MainNotions.WachCoordinates Formalism.MainNotions.WachCoordinates.Br Formalism.ExponentWindows Formalism.ExponentWindows.G TensorProduct Formalism.MainNotions.N.Ln03
variable {G : Type} [Group G] {Qp K₀ K : Type} [Field Qp] [Field K₀] [Field K]
    [Algebra Qp K₀] [Algebra Qp K] [Algebra K₀ K] [IsScalarTower Qp K₀ K]
    {B BdR : Type} [CommRing B] [CommRing BdR] [Algebra Qp B] [Algebra K₀ B] [IsScalarTower Qp K₀ B]
    [Algebra Qp BdR] [Algebra K₀ BdR] [Algebra K BdR] [IsScalarTower Qp K BdR]
    [IsScalarTower K₀ K BdR] [IsScalarTower Qp K₀ BdR]
    (PD : PeriodData G Qp K₀ K B BdR)
    {LL : Type} [Field LL] [Algebra Qp LL]
    {V : Type} [AddCommGroup V] [Module LL V] [Module Qp V] [IsScalarTower Qp LL V]
theorem _root_.solution (ρ : Representation LL G V) : Antitone (FilCris PD ρ)  := by
  have hle : ∀ a : ℤ, FilV PD (LL := LL) (V := V) (a + 1) ≤ FilV PD (LL := LL) (V := V) a := by
    intro a
    unfold FilV
    rintro _ ⟨y, rfl⟩
    refine ⟨AlgebraTensorModule.map (LinearMap.id : V →ₗ[LL] V)
      (Submodule.inclusion (show (PD.Fil (a + 1)).restrictScalars Qp ≤ (PD.Fil a).restrictScalars Qp from PD.Fil_anti a)) y, ?_⟩
    induction y using TensorProduct.induction_on with
    | zero => simp
    | tmul v b => simp
    | add x y hx hy => simp only [map_add, hx, hy]
  have hanti : Antitone (FilV PD (LL := LL) (V := V)) := antitone_int_of_succ_le hle
  intro a b hab
  unfold FilCris
  exact inf_le_inf_left _ (Submodule.comap_mono (hanti hab))

