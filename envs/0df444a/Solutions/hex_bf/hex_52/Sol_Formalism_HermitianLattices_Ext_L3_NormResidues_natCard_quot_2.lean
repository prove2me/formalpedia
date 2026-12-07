-- Prove2me | solution 2 for Formalism.HermitianLattices.Ext.L3.NormResidues.natCard_quot
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T14:15:07.720708+00:00
-- url     : https://prove2.me/submissions/28611587-501e-4a5d-afb5-0672a62d33dc

import Definitions.hex_35.hex_49.Def_Formalism_GL3MeanSquares_GenusMeanAsymptotics_UnimodularClassRepresentatives_CardSumNormFibres
import Definitions.hex_a3.hex_1e.Def_Formalism_GL3MeanSquares_GenusMeanAsymptotics_UnimodularClassRepresentatives_ExistsSqAbsNormOfInert
import Definitions.hex_3f.hex_d5.Def_Formalism_GL3MeanSquares_GenusMeanAsymptotics_UnimodularClassRepresentatives_NormRepCountSplitOne
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField Module
noncomputable section
open Formalism Formalism.HermitianLattices Formalism.HermitianLattices.Ext Formalism.HermitianLattices.Ext.L3
variable {K : Type} [Field K] [NumberField K] [StarRing K]
open Formalism.HermitianLattices.Ext.L3.NormResidues
theorem solution (P : Ideal (𝓞 K)) : Nat.card (𝓞 K ⧸ P) = Ideal.absNorm P := by 
  first | rfl | exact Iff.rfl | (ext; rfl) | simp
