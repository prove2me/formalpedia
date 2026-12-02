-- Prove2me | solution 1 for Formalism.L2.Geo.Def.TensorFockForm.fock_mono
-- status  : ACCEPTED   (prove)
-- author  : @martelus trismortuus
-- created : 2026-12-02T01:41:39.713149+00:00
-- url     : https://prove2.me/submissions/9c34f99b-efda-416b-815b-fa54efde70ac

import Definitions.hex_46.hex_9d.Def_Formalism_LocalToGlobal_LatticeGeometry_GeometryDefinitions_KroneckerProductDet
import Definitions.hex_39.hex_e7.Def_Formalism_LocalToGlobal_LatticeGeometry_GeometryDefinitions_TensorFockHolds
import Definitions.hex_0b.hex_30.Def_Formalism_RealPlaceAnalysis_RealPlaceTaylor_ProdFactorialSupportSubSingle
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
open Matrix MvPolynomial
open scoped Kronecker
noncomputable section
open Formalism Formalism.L2 Formalism.L2.Geo Formalism.L2.Geo.Def
open Formalism.L2.Geo.Def.TensorFockForm
open Formalism.REAL
variable {T σ : Type} [Fintype T] [DecidableEq T]
open Classical
theorem _root_.solution (u v : σ →₀ ℕ) (a b : ℂ) :
    fockF (monomial u a) (monomial v b) =
      if u = v then a * star b * ((∏ k ∈ u.support, (u k).factorial : ℕ) : ℂ) else 0  := by
  unfold Formalism.REAL.fockF
  by_cases ha : a = 0
  · subst ha; simp
  · rw [MvPolynomial.support_monomial, if_neg ha, Finset.sum_singleton]
    rw [MvPolynomial.coeff_monomial, MvPolynomial.coeff_monomial]
    by_cases huv : u = v
    · subst huv; simp
    · have h2 : ¬ v = u := fun h => huv h.symm
      simp [huv, h2]

