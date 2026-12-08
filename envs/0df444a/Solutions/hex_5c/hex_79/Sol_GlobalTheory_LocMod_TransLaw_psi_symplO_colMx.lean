-- Prove2me | solution 1 for GlobalTheory.LocMod.TransLaw.psi_symplO_colMx
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-08T01:49:36.844392+00:00
-- url     : https://prove2.me/submissions/4f06d644-eba2-4ee2-b7ed-cfe48f7e484e

import Mathlib
import Definitions.hex_2f.hex_d7.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_ExistsUnitarySupportedAtPlaceOfMulEqIdem
import Definitions.hex_fb.hex_b9.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_PlacesToAdeles
import Definitions.hex_a7.hex_29.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CmHostImaginaryGeneratorNeZero
import Definitions.hex_75.hex_da.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_LocalFlatMapTranslationLawsJacobiToBesselFree
import Theorems.hex_db.hex_d5.Thm_GlobalTheory_LocMod_TransLaw_pairS_colMx
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_d1.hex_4f.Thm_GlobalTheory_DualPairCheck_cA_incA
import Theorems.hex_2c.hex_eb.Thm_GlobalTheory_DualPairCheck_star_purely_imaginary_eq_neg
import Theorems.hex_ce.hex_5d.Thm_GlobalTheory_DualPairCheck_trace_cA
import Theorems.hex_b6.hex_f1.Thm_GlobalTheory_MixModel_HypDec_symplOH_extX_extY
import Theorems.hex_b3.hex_a9.Thm_GlobalTheory_OrientedSmall_cA_incA


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR.Datum MeasureTheory Matrix ValuativeRel
open GlobalTheory.MixModel GlobalTheory.MixPer GlobalTheory.Unf GlobalTheory.LocMod
open GlobalTheory GlobalTheory.LocMod GlobalTheory.LocMod.TransLaw
variable {D : D7} {k : Type} [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k] (p : Place D k)
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {T : HSp D} {ρ : ℕ} (X : Matrix (Fin T.rank) (Fin ρ) D.host.E) {Y : Type} [Fintype Y] [DecidableEq Y]
  (FT : Frame k T.rank Y) (r : Y) (i : Fin ρ) (b : k)
namespace GlobalTheory.LocMod.TransLaw
theorem _root_.solution {ψ : AddChar (AF D.host.F) ℂ} {ψk : AddChar k Circle} (hχ : p.IsChar ψ ψk) {S S₀ : HSp D}
    (d : HypDec S S₀ ρ) : ψ (symplO S T (d.extX T (rat X)) (d.extY T (colMx p FT r i b))) =
      (ψk (-(b * pairVal p FT X r i)) : ℂ) := by
  have h4 : (2 : AF D.host.F) * algebraMap D.host.F (AF D.host.F) (1 / 2) = 1 := by
    rw [← map_ofNat (algebraMap D.host.F (AF D.host.F)) 2, ← map_mul]; norm_num
  have h1 : symplO S T (d.extX T (rat X)) (d.extY T (colMx p FT r i b)) =
      Algebra.trace (AF D.host.F) (AE D) (incA D D.host.xi0 * pairS T (rat X) (colMx p FT r i b)) := by
    have h0 : algebraMap D.host.F (AF D.host.F) (1 / 2) * symplO S T (d.extX T (rat X)) (d.extY T (colMx p FT r i b)) =
        algebraMap D.host.F (AF D.host.F) (1 / 2) *
          Algebra.trace (AF D.host.F) (AE D) (incA D D.host.xi0 * pairS T (rat X) (colMx p FT r i b)) :=
      d.symplOH_extX_extY T (rat X) (colMx p FT r i b)
    rw [← one_mul (symplO _ _ _ _), ← h4, mul_assoc, h0, ← mul_assoc, h4, one_mul]
  have h2 : ∀ w : k, cA D (incA D D.host.xi0 * p.ι (-w)) = incA D D.host.xi0 * cA D (p.ι w) := fun w => by
    rw [map_mul (cA D), GlobalTheory.DualPairCheck.cA_incA, GlobalTheory.DualPairCheck.star_purely_imaginary_eq_neg, map_neg (incA D), map_neg p.ι,
      map_neg (cA D), neg_mul_neg]
  rw [hχ, h1, pairS_colMx, ← h2, GlobalTheory.DualPairCheck.trace_cA]
  rfl
end GlobalTheory.LocMod.TransLaw
