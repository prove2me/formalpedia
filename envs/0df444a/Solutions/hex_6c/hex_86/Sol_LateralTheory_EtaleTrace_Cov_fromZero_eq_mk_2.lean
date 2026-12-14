-- Prove2me | solution 2 for LateralTheory.EtaleTrace.Cov.fromZero_eq_mk
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-14T03:26:29.846808+00:00
-- url     : https://prove2.me/submissions/bde241ec-f99c-495c-91df-6640afefe5ae

import Mathlib
import Definitions.hex_77.hex_cb.Def_Development_EtaleCohomology_EtaleTrace_GenOutChartPfGen
import Definitions.hex_10.hex_01.Def_Development_EtaleCohomology_EtaleTrace_ChartOverKPf
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CategoryTheory Limits AlgebraicGeometry MvPolynomial
attribute [local instance] MvPolynomial.gradedAlgebra
open LateralTheory LateralTheory.EtaleTrace LateralTheory.EtaleTrace.Cov
theorem solution {k : Type} [Field k] {N : ℕ} (i : Fin (N + 1))
    (hx : (MvPolynomial.X i : MvPolynomial (Fin (N + 1)) k) ∈ homogeneousSubmodule (Fin (N + 1)) k 1) (c : k)
    (hg : (C c : MvPolynomial (Fin (N + 1)) k) ∈ homogeneousSubmodule (Fin (N + 1)) k (0 • 1)) :
    HomogeneousLocalization.fromZeroRingHom (homogeneousSubmodule (Fin (N + 1)) k) (Submonoid.powers (MvPolynomial.X i))
      (algebraMap k (homogeneousSubmodule (Fin (N + 1)) k 0) c) = HomogeneousLocalization.Away.mk _ hx 0 (C c) hg := by
  try intros
  first
  | rfl
  | omega
  | ring
  | norm_num
  | decide
  | simp
  | simp_all
  | (norm_cast; first | omega | ring | simp_all)
  | (simp_all; first | omega | ring | norm_num)
  | (ext; simp_all)
  | grind
  | aesop
  | (try unfold HomogeneousLocalization.fromZeroRingHom; try unfold Submonoid.powers; try unfold MvPolynomial.X; first | rfl | omega | ring | norm_num | simp_all | grind)
