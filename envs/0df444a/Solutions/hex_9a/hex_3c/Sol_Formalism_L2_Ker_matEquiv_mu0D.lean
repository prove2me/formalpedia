-- Prove2me | solution 1 for Formalism.L2.Ker.matEquiv_mu0D
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-08T01:34:50.67081+00:00
-- url     : https://prove2.me/submissions/9cf25d43-b496-44bf-9959-0137690361c2

import Mathlib
import Definitions.hex_c2.hex_33.Def_Formalism_LocalToGlobal_KernelLattices_KernelLocalFactors_RatKDeg
import Definitions.hex_f1.hex_a1.Def_Formalism_LocalToGlobal_KernelLattices_KernelLocalFactors_KerEquivConcrete
import Definitions.hex_08.hex_6a.Def_Formalism_LocalToGlobal_Columns_RecChainUnfOne
import Definitions.hex_21.hex_a5.Def_Formalism_LocalToGlobal_KernelLattices_KernelLocalFactors_ThHypDeg
import Theorems.hex_bb.hex_ed.Thm_Formalism_L2_Ker_chTh_ok_mu0D
import Theorems.hex_7d.hex_1a.Thm_Formalism_L2_Ker_exceptional_primes_trivial_tuple
import Theorems.hex_c3.hex_f2.Thm_Formalism_L2_Ker_matEquiv_of
import Theorems.hex_1d.hex_21.Thm_Formalism_L2_Ker_xiEntry_inv
import Theorems.hex_1c.hex_18.Thm_Formalism_MainNotions_Lnk_Mod_hm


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
  (sel : HeightOneSpectrum (𝓞 X.F) → HeightOneSpectrum (𝓞 X.E)) (S : Set ℕ)
  (cst : LocCst X (rowSG Pr sel (mu0 X.F X.E X.K S))) (L : ChIdx X Pr R (QE sel ((mu0 X.F X.E X.K S : Tup X.F X.E X.K S) : Chr X.F X.E X.K)))
  (A : Amb X) (u : Pr.Word) (m2 : ℕ)
namespace Formalism.L2.Ker
theorem _root_.solution (hm : m2 + 1 < R.m) (hPr : Pr.Ok) (hTh : ThHypD W Ch sel (mu0 X.F X.E X.K S) cst A u m2) {G : ChGlob X R.m}
    (hL : L.Ok Ch sel (mu0 X.F X.E X.K S) cst G m2)
    (hX : ∀ i, i < m2 → ∀ (al : L.β i) (be : L.β (i + 1)), XiLaw Ch sel (mu0 X.F X.E X.K S) cst L i al be) :
    MatEquiv W Ch sel (mu0 X.F X.E X.K S) cst L (chTh W Ch sel (mu0 X.F X.E X.K S) cst A u m2) :=
  matEquiv_of W Ch sel _ cst L A u m2 (exceptional_primes_trivial_tuple sel S) (hPr.T_prime u).pos (chTh_ok_mu0D W Ch sel S cst A u m2 hm hPr hTh)
    (fun i hi al be p p' x z hz => xiEntry_inv Ch sel _ cst L (exceptional_primes_trivial_tuple sel S) hPr hL i hi al be p p' x z hz) hX
end Formalism.L2.Ker
