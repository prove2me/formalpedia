-- Prove2me | solution 1 for Formalism.L2.DIV.nb_map_nablaSq
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-28T07:49:20.242144+00:00
-- url     : https://prove2.me/submissions/ee40f579-05be-4296-9dc7-3ef76e858ee3

import Definitions.hex_eb.hex_bc.Def_Formalism_LocalToGlobal_Divisibility_CoefModLemmas
import Definitions.hex_c5.hex_1e.Def_Formalism_LocalToGlobal_Columns_PolyFnLemmas
import Definitions.hex_2f.hex_54.Def_Formalism_LocalToGlobal_Columns_LocWLemmas
import Definitions.hex_4d.hex_6a.Def_Formalism_LocalRingCardinality_RankBoundMonotoneInDimension
import Definitions.hex_ff.hex_ee.Def_Formalism_LocalToGlobal_Columns_CoefficientsModP_LatticeBasisExistsHolds
import Definitions.hex_21.hex_0d.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_SpanLocalIff
import Definitions.hex_01.hex_1b.Def_Formalism_LocalToGlobal_Columns_CoefficientsModP_NablaIndependenceHolds
import Theorems.hex_cc.hex_b4.Thm_Formalism_GradedWeylDivisibility_ldlat_map_bidet
import Theorems.hex_68.hex_af.Thm_Formalism_GradedWeylDivisibility_standardMonomialSpanDomain


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MvPolynomial NumberField IsDedekindDomain
open scoped Matrix Pointwise
noncomputable section
open Formalism Formalism.L2 Formalism.L2.DIV
open Formalism.BasicNotions
variable {K : Type} [Field K] {ι : Type} [Fintype ι] {n : ℕ}
namespace Formalism.L2.DIV
theorem _root_.solution (R : Type) [CommRing R] [IsDomain R] [Algebra R K] (lam : DomWeight n) :
    (nablaSq R n lam).map (mapAlgHom (σ := Fin n × Fin n) (Algebra.ofId R K)).toLinearMap =
      Submodule.span R (bideterminantsOfShape K lam.natW) := by
  unfold nablaSq
  rw [Formalism.GradedWeylDivisibility.standardMonomialSpanDomain R n n lam.natW, Submodule.map_span]
  congr 1
  ext f
  constructor
  · rintro ⟨_, ⟨N, sz, hsz, I, h, rfl⟩, rfl⟩
    exact ⟨N, sz, hsz, I, h, Formalism.GradedWeylDivisibility.ldlat_map_bidet _ _ _ _⟩
  · rintro ⟨N, sz, hsz, I, h, rfl⟩
    exact ⟨_, ⟨N, sz, hsz, I, h, rfl⟩, Formalism.GradedWeylDivisibility.ldlat_map_bidet _ _ _ _⟩
end Formalism.L2.DIV
