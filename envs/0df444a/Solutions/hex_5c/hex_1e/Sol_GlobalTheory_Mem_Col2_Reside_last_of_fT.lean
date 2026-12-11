-- Prove2me | solution 1 for GlobalTheory.Mem.Col2.Reside.last_of_fT
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-10T21:02:04.883131+00:00
-- url     : https://prove2.me/submissions/bd93cccc-fe38-4ef0-8fed-9f19b31e766f

import Mathlib
import Definitions.hex_7a.hex_e4.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_LatAtLattice
import Definitions.hex_77.hex_ef.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_FunKilled
import Definitions.hex_11.hex_47.Def_Formalism_LocalToGlobal_Columns_RecLevelStep
import Definitions.hex_95.hex_93.Def_Formalism_LocalToGlobal_Columns_LevPackFrLat
import Definitions.hex_5c.hex_be.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_TrueColumnSpacesStandardInFrameCoords
import Definitions.hex_8b.hex_30.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_InclMulInvMul
import Theorems.hex_e3.hex_06.Thm_GlobalTheory_Mem_Col2_Reside_ker_of_prime
import Theorems.hex_d8.hex_c0.Thm_GlobalTheory_Mem_Col2_Reside_ex_ne
import Theorems.hex_78.hex_1e.Thm_GlobalTheory_Mem_Col2_Reside_last_of_psiC
import Theorems.hex_47.hex_00.Thm_GlobalTheory_Mem_Col2_Reside_fT_of_last
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_f7.hex_31.Thm_Formalism_L2_Col_rll_incl_int


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.MainNotions Formalism.L2.Col Formalism.L2.DIV Formalism.L2.Ker Formalism.UG Formalism.L2.Forms GlobalTheory.Mem GlobalTheory.Mem.Chr GlobalTheory.Mem.Col2 GlobalTheory.Mem.Col2.TC Matrix
open scoped TensorProduct
attribute [local instance] GlobalTheory.Mem.Col2.starE Formalism.BasicNotions.Host.cmStar
noncomputable section
open GlobalTheory GlobalTheory.Mem GlobalTheory.Mem.Col2 GlobalTheory.Mem.Col2.Reside
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [StarRing E] [Algebra F E]
variable (hc : Formalism.BasicNotions.CMData F E) (n : ℕ) [NeZero n] {ST : Finset (Pl E)} {π : 𝓞 E} (v : HeightOneSpectrum (𝓞 F))
local notation "Rv" => E ⊗[F] v.adicCompletion F
local notation "ιv" => inclE (F := F) (E := E) (v.adicCompletion F)
local notation "𝒪v" => Formalism.BasicNotions.intV E v
local notation "pE" => algebraMap (𝓞 E) E π
variable (h : BasePi ST π)
include h
variable {M : Type} [AddCommGroup M] [Module (Formalism.BasicNotions.intV E v) M] (fT : baseDualV hc n ST v →ₗ[Formalism.BasicNotions.intV E v] M)
  (hL : ∀ x : baseDualV hc n ST v, x.1 ∈ latS (F := F) (v.adicCompletion F) (Formalism.BasicNotions.intV E v) (baseLb E n ST) → fT x = 0)
include hL
omit hL
include hL
namespace GlobalTheory.Mem.Col2.Reside
theorem _root_.solution {P : Pl E} (hcardP : (Nat.card (𝓞 E ⧸ P.asIdeal)).Prime) (huniq : ∀ Q ∈ ST, IsOver v Q → Q = P)
    (hne : fT ≠ 0) (hq : ∀ m : M, (⟨ιv (star pE), rll_incl_int v (cO E π)⟩ : 𝒪v) • m = 0) (x : baseDualV hc n ST v)
    (hx : fT x = 0) : x.1 (lastIdx n) ∈ 𝒪v :=
  last_of_psiC hc n v h huniq x (ker_of_prime fT.toAddMonoidHom (psiC hc n v h P) hcardP (ex_ne hc n v h fT hne)
    (fun y hy => fT_of_last hc n v h fT hL hq y (last_of_psiC hc n v h huniq y hy)) x hx)
end GlobalTheory.Mem.Col2.Reside
