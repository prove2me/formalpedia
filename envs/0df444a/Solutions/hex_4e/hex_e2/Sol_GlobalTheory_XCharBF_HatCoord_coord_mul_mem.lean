-- Prove2me | solution 1 for GlobalTheory.XCharBF.HatCoord.coord_mul_mem
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-08T03:59:26.587367+00:00
-- url     : https://prove2.me/submissions/6299a2a8-7d6c-4027-a0b9-f13f7f0c2c11

import Mathlib
import Definitions.hex_d5.hex_c6.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_TmulMemComplId
import Definitions.hex_38.hex_1f.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_BesselVertexLatticeSplitsAlongWitt
import Definitions.hex_54.hex_44.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_CompletedDiagonalCoordinateMemCompletionConjAA
import Theorems.hex_be.hex_40.Thm_GlobalTheory_XCharBF_HatCoord_rev_ne
import Theorems.hex_3c.hex_1c.Thm_GlobalTheory_XCharBF_HatCoord_colsOf_pair
import Theorems.hex_d3.hex_58.Thm_P2M_GlobalTheory_XCharBF_HatCoord_e__scaled_f7ff4d006153
import Theorems.hex_4d.hex_90.Thm_GlobalTheory_XCharBF_HatCoord_ideal_smul_auxiliary_vector_mem_lattice
import Theorems.hex_30.hex_e8.Thm_GlobalTheory_XCharBF_HatCoord_pair_mem
import Theorems.hex_a0.hex_73.Thm_Formalism_L2_Pj_FJ_FnVia_smul_apply
import Theorems.hex_02.hex_ef.Thm_ReciprocityTheory_L2DbarEstimates_Ck_d


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR Formalism.IndefR.Datum Formalism.IndefR.Links MeasureTheory IsDedekindDomain NumberField Matrix
open GlobalTheory.MixModel GlobalTheory.MixPer GlobalTheory.Grow GlobalTheory.Unf GlobalTheory.ChiGrid GlobalTheory.FunObj GlobalTheory.SepRows GlobalTheory.Asc
open scoped TensorProduct
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory.FinPl (Lat idAt idOff intAt grpAt grpOff MxAt latV latA InK MonoAt OrthAt PrimAt ColsAt)
open scoped nonZeroDivisors ContDiff
open GlobalTheory.AscFin
open GlobalTheory.XCharBF
noncomputable section
open GlobalTheory GlobalTheory.XCharBF GlobalTheory.XCharBF.HatCoord
open GlobalTheory.MonoBes
open scoped Pointwise
variable {D : D7}
namespace GlobalTheory.XCharBF.HatCoord
theorem _root_.solution {A B B₀ A' B' B₀' : HSp D} {c c' ρ : ℕ} (a : HermitianOrthogonalExtensionData A B c (-1)) (d : HypDec B B₀ ρ)
    (hd : IsAuxiliaryVectorWittDec a d) (hc : 2 * ρ ≤ c) (a' : HermitianOrthogonalExtensionData A' B' c' (-1)) (d' : HypDec B' B₀' ρ) (hd' : IsAuxiliaryVectorWittDec a' d')
    (hc' : 2 * ρ ≤ c') (Λ : Lat A) (𝔟 : Fin c → FractionalIdeal (𝓞 D.host.E)⁰ D.host.E) (Λ' : Lat A')
    (𝔟' : Fin c' → FractionalIdeal (𝓞 D.host.E)⁰ D.host.E) {x : Matrix (Fin B'.rank) (Fin B.rank) D.host.E}
    (hx : x ∈ homLat (a.lat Λ 𝔟) (a'.lat Λ' 𝔟')) (p : Fin ρ) {b : D.host.E}
    (hb : b ∈ 𝔟 (Fin.castLE (by omega) p : Fin c).rev) :
    (d'.qY * x * d.e') p p * b ∈ 𝔟' (Fin.castLE (by omega) p : Fin c').rev := by
  have hx' : ∀ y ∈ a.lat Λ 𝔟, x *ᵥ y ∈ a'.lat Λ' 𝔟' := hx
  have hv := pair_mem a' Λ' 𝔟' (Fin.castLE (by omega) p : Fin c') (rev_ne hc' p)
    (hx' _ (ideal_smul_auxiliary_vector_mem_lattice a Λ 𝔟 _ hb))
  obtain ⟨h0', he', s', hs'⟩ := hd'
  have hcol : (fun k => b * a.a k (Fin.castLE (by omega) p : Fin c).rev) =
      (b * star ((-D.host.xi0) ^ (p.1 + 1))) • fun k => d.e' k p := by
    funext k
    rw [Pi.smul_apply, smul_eq_mul, ← e'_scaled a d hd hc p k]
    ring
  rw [hcol, Matrix.mulVec_smul, Matrix.mulVec_smul, Pi.smul_apply, smul_eq_mul] at hv
  have hent : (d'.qY * x * d.e') p p = ((d'.eᴴ * B'.gram) *ᵥ (x *ᵥ fun k => d.e' k p)) p := by
    rw [Matrix.mulVec_mulVec]
    rfl
  rw [hent, he', colsOf_pair]
  convert hv using 1
  ring
end GlobalTheory.XCharBF.HatCoord
