-- Prove2me | solution 1 for GlobalTheory.T.couplingCoset_congr_index_frames_localLattices
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-09T18:42:25.088849+00:00
-- url     : https://prove2.me/submissions/1f3f52c6-27a6-400d-9abe-41aaa6798410

import Mathlib
import Definitions.hex_1d.hex_68.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_CouplingCosetCongrIndexFramesLocalLattices
import Mathlib
import Definitions.hex_7a.hex_e4.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_LatAtLattice
import Definitions.hex_a3.hex_ce.Def_Formalism_LocalToGlobal_Columns_TiedUpDnA
import Definitions.hex_3b.hex_18.Def_Formalism_LocalToGlobal_Columns_TiedUpDnLoc
import Definitions.hex_59.hex_24.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_CouplingCosetCongrIndexFramesLocalLatticesStatement
import Theorems.hex_13.hex_21.Thm_GlobalTheory_Mem_Col2_cosetIn_congr
import Theorems.hex_55.hex_bd.Thm_UpperTheory_MUQ_mu


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.MainNotions Formalism.HermitianLatticesTheory Formalism.L2.Col Formalism.L2.DIV Formalism.L2.Ker Formalism.UG Formalism.UG.P Formalism.L2.Forms GlobalTheory.Mem GlobalTheory.Mem.Chr GlobalTheory.Mem.Col2 GlobalTheory.Mem.Col2.TC Matrix
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ {X : Fields} {Pr : Primes X} {R : Ranks} {sel : HeightOneSpectrum (𝓞 X.F) → HeightOneSpectrum (𝓞 X.E)} {S : Set ℕ} {mu : Tup X.F X.E X.K S} {cst : LocCst X (rowSG Pr sel mu)} {u : Pr.Word} {j : ℕ} (p p' : PtAt R sel mu cst u j), p.1.2 = p'.1.2 → p.1.1.fr = p'.1.1.fr → (∀ w : Pr.vGs, localization₂ w.1.asIdeal p.1.1.deco.1.N = localization₂ w.1.asIdeal p'.1.1.deco.1.N ∧ p.1.1.deco.1.be w = p'.1.1.deco.1.be w) → cosetIn p = cosetIn p' := by
  first | exact @GlobalTheory.Mem.Col2.cosetIn_congr | exact GlobalTheory.Mem.Col2.cosetIn_congr | (intros; apply GlobalTheory.Mem.Col2.cosetIn_congr <;> assumption)
end _root_.GlobalTheory.T
