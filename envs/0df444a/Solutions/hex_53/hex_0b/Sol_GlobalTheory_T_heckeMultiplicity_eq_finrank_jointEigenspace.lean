-- Prove2me | solution 1 for GlobalTheory.T.heckeMultiplicity_eq_finrank_jointEigenspace
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-05T08:05:28.909195+00:00
-- url     : https://prove2.me/submissions/7ad0915b-8e69-4287-a254-622c6b8fc10a

import Mathlib
import Definitions.hex_e7.hex_50.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_HeckeMultiplicityEqFinrankJointEigenspace
import Definitions.hex_fe.hex_34.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_RingSpecNormalisedCharacterEq
import Definitions.hex_8f.hex_52.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_HeckeMultiplicityEqFinrankJointEigenspaceStatement
import Theorems.hex_39.hex_10.Thm_GlobalTheory_HeightCounting_mult_eq_finrank_jointEig

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.N Formalism.ConjugateSelfDual ReciprocityTheory.Gal ReciprocityTheory.Aut Formalism.AUTREP Formalism.L2 Formalism.L2.Host Formalism.L2.NT Formalism.IndefR.NX GlobalTheory.HeightCounting NumberField IsDedekindDomain Polynomial
set_option maxHeartbeats 1000000
theorem solution : ∀ (D : D7) (Pl : PlSide D) (M : MtFam D) (C : NChoice D) (big : D.what₂.places.Pl → Finset ℂ) (X : LocNd (lay0 D)) (T : LocTw X) (Sp : NdSpec Pl M C big X T) (j : ℕ) (w : D.what₂.places.Pl) (i : X.nd.Loc) (h : i ∈ X.nd.locs j w) (x : X.nd.X i), X.nd.mult i x = Module.finrank (FractionRing (Sp.B.Oc j w)) ↥(⨅ (v : PlE D.host) (k : ℕ) (_ : GenAt D (D.what₂.places.resChar w) (Sp.B.Qc j w) v k), Module.End.eigenspace (Sp.B.hK j w v k) (algebraMap (Sp.B.Oc j w) (FractionRing (Sp.B.Oc j w)) (Sp.phO j w i h ((X.nd.hT i v k : X.nd.X i → X.nd.O i) x)))) := by
  first | exact @GlobalTheory.HeightCounting.mult_eq_finrank_jointEig | exact GlobalTheory.HeightCounting.mult_eq_finrank_jointEig | (intros; apply GlobalTheory.HeightCounting.mult_eq_finrank_jointEig <;> assumption)
