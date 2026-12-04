-- Prove2me | solution 1 for Formalism.L2.Ker.inFr_int
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-04T01:53:55.976708+00:00
-- url     : https://prove2.me/submissions/7bf3c72f-c788-4f73-aa03-907f8a6e2e6a

import Mathlib
import Definitions.hex_a8.hex_04.Def_Formalism_LocalToGlobal_KernelLattices_ColInst
import Definitions.hex_30.hex_6d.Def_Formalism_LocalToGlobal_KernelLattices_KernelLocalFactors_ColInst
import Definitions.hex_50.hex_f4.Def_Formalism_LocalToGlobal_Columns_ChainInstY
import Definitions.hex_d0.hex_de.Def_Formalism_LocalToGlobal_KernelLattices_KernelLocalFactors_KerEquivFr
import Definitions.hex_1f.hex_1b.Def_Formalism_LocalToGlobal_KernelLattices_KernelLocalFactors_KerEquivGen
import Definitions.hex_42.hex_67.Def_Formalism_LocalToGlobal_KernelLattices_KernelLocalFactors_KerEquivStmt
import Definitions.hex_04.hex_38.Def_Formalism_LocalToGlobal_KernelLattices_KernelLocalFactors_ModulusDivPrimePowIntegralBad
import Definitions.hex_af.hex_58.Def_Formalism_LocalToGlobal_KernelLattices_KernelLocalFactors_MemGoodPrimesOfNoExceptional
import Definitions.hex_f1.hex_a1.Def_Formalism_LocalToGlobal_KernelLattices_KernelLocalFactors_KerEquivConcrete
import Theorems.hex_a2.hex_95.Thm_Formalism_L2_Ker_frsF_at
import Theorems.hex_ac.hex_e8.Thm_Formalism_L2_Col_SameAt_symm
import Theorems.hex_3b.hex_41.Thm_Formalism_L2_Ker_Cong1_symm
import Theorems.hex_6f.hex_c0.Thm_Formalism_L2_Ker_xqMem_stdAt
import Theorems.hex_52.hex_99.Thm_Formalism_L2_Ker_xqSingle_mem
import Theorems.hex_dc.hex_65.Thm_Formalism_L2_Th1_H_IsQuadFn0_symm
import Theorems.hex_07.hex_ef.Thm_Formalism_L2_Th1_H_IsQuadFn_symm
import Theorems.hex_55.hex_bd.Thm_UpperTheory_MUQ_mu


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain
noncomputable section
open Formalism Formalism.L2 Formalism.L2.Ker
open Formalism.BasicNotions Formalism.HermitianLatticesTheory Formalism.L2.DIV Formalism.L2.Col
variable {X : Fields} {Pr : Primes X} {R : Ranks} (W : Wts X Pr.Word R) (Ch : Chars X Pr R.m)
  (sel : HeightOneSpectrum (𝓞 X.F) → HeightOneSpectrum (𝓞 X.E)) {S : Set ℕ}
  (mu : Tup X.F X.E X.K S) (cst : LocCst X (rowSG Pr sel mu)) (L : ChIdx X Pr R (QE sel (mu : Chr X.F X.E X.K)))
  {u : Pr.Word}
open Classical
namespace Formalism.L2.Ker
theorem _root_.solution {i : ℕ} (p : ChPt (R := R) sel mu u i) (p' : ChPt (R := R) sel mu u (i + 1)) (P : rowSG Pr sel mu) (hP : P.1 ∈ Pr.vGs)
    (w : HomE X.E (R.N i) (R.N (i + 1))) (hw : w ∈ homAt (Sall sel mu u) p.deco.1.N p'.deco.1.N) (s : Fin (R.N i)) (l : Fin (R.N (i + 1))) :
    IntAt P.1 ((inFr (frsF sel mu p P) (frsF sel mu p' P) w) (Pi.single s 1) l) := by
  have h1 : frsF sel mu p P (Pi.single s 1) ∈ p.deco.1.at P.1 := (frsF_at sel mu p P hP _).2 (xqSingle_mem (P := P.1) s)
  have h2 := hw P.1 (Finset.mem_union_right _ P.2) _ h1
  have h3 : (frsF sel mu p' P).symm (w (frsF sel mu p P (Pi.single s 1))) ∈ stdAt X.E (R.N (i + 1)) P.1 :=
    (frsF_at sel mu p' P hP _).1 (by rwa [LinearEquiv.apply_symm_apply])
  exact (xqMem_stdAt (P := P.1) _).1 h3 l
end Formalism.L2.Ker
