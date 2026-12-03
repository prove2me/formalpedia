-- Prove2me | solution 1 for Formalism.MainNotions.N.K.evEM_onto
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-02T18:40:13.10834+00:00
-- url     : https://prove2.me/submissions/c5dff3d5-ab18-4783-a395-1b5d53c65b37

import Definitions.hex_ee.hex_40.Def_Formalism_WachLatticeTwists_RealDisplaySplitting_GaloisTheoremThirdForms
import Definitions.hex_ea.hex_bc.Def_Formalism_AdmissibleDesigns_RankReductionIdempotentOne
import Theorems.hex_7a.hex_89.Thm_Formalism_MainNotions_N_K_lv_lmk
import Theorems.hex_72.hex_9b.Thm_Formalism_MainNotions_N_K_evEM_val
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] Formalism.GaloisCohomology.scalRep_apply



set_option autoImplicit false
variable [hT2Core : Fact ReciprocityTheory.ChartRestriction.T2.Core]
open Finset Classical
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.N Formalism.MainNotions.N.K
open Formalism.NG Formalism.RepresentationBoundsCohomology.BR Formalism.RepresentationBoundsCohomology.SF
variable {O : Type} [CommRing O] [IsDomain O] [IsDiscreteValuationRing O] {A : Type} [Ring A] [Algebra O A]
  {m : Type} [Fintype m] [DecidableEq m]
namespace Formalism.MainNotions.N.K
theorem _root_.solution (ρ₁ : A →ₐ[O] Matrix m m O) (h1 : Fintype.card m = 1) (E : A) (δO : O)
    (hE : ρ₁ E = δO • (1 : Matrix m m O)) : Function.Surjective (evEM ρ₁ E δO hE) := by
  rintro ⟨x, hx⟩
  obtain ⟨y, rfl⟩ := Ideal.mem_span_singleton'.1 hx
  refine ⟨lmk O E (y • E) (Submodule.smul_of_tower_mem _ y (Submodule.mem_span_singleton_self E)), Subtype.ext ?_⟩
  rw [evEM_val, incl_apply, lv_lmk]
  show (ρ₁ (y • E)).trace = y * δO
  rw [map_smul, hE, Matrix.trace_smul, Matrix.trace_smul, Matrix.trace_one, h1, smul_eq_mul, smul_eq_mul]
  simp
end Formalism.MainNotions.N.K
