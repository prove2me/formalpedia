-- Prove2me | solution 2 for LateralTheory.EtaleFoundations.EtaDelta.phi_eq
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T13:36:11.795982+00:00
-- url     : https://prove2.me/submissions/9bd71f1a-4d8a-4f8f-afae-7f578dec6644

import Definitions.hex_4d.hex_af.Def_Development_EtaleCohomology_TateTwists_CupflipHomotopyPf
import Definitions.hex_4d.hex_57.Def_Development_EtaleCohomology_TateTwists_EtaleAlexanderWhitneyCupLeibnizOfPairing
import Definitions.hex_b9.hex_f2.Def_Development_EtaleCohomology_TateTwists_CupflipEtaDeltaPf
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CategoryTheory Limits AlgebraicGeometry Opposite CochainComplex CochainComplex.HomComplex GlobalTheory.EtC
open LateralTheory.KummerTheory.AW LateralTheory.EtaleFoundations.AWLeib
open LateralTheory LateralTheory.EtaleFoundations LateralTheory.EtaleFoundations.EtaDelta
variable {R : Type} [CommRing R]
variable {I J K : Cx R} (μ : Pair I J K) {E : Spc} {n m k : ℤ} (hk : n + m = k)
  (α : Cochain ((chains R).obj E) I n) (β : Cochain ((chains R).obj E) J m)
theorem solution {N : ℕ} {U : Scheme.{0}} (x : Sx E N U) (w : ℤ) (c : Pr N →₀ ℤ) :
    phi μ hk α β x w c = Finsupp.linearCombination ℤ (phiT μ hk α β x w) c := by 
  first | rfl | exact Iff.rfl | (ext; rfl) | simp
