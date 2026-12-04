-- Prove2me | solution 1 for Formalism.IndefR.Cx.partsOrth_at
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-03T13:46:13.01191+00:00
-- url     : https://prove2.me/submissions/f5e63837-8f6a-4d64-965d-9bc2313af7b0

import Mathlib
import Definitions.hex_d8.hex_bd.Def_Formalism_LocalToGlobal_IndefiniteReal_CxCutEP
import Definitions.hex_ac.hex_2c.Def_Formalism_LocalToGlobal_IndefiniteReal_CxCutPO
import Theorems.hex_5f.hex_7f.Thm_Formalism_IndefR_Cx_OrthogonalPartDecomposition_res_eq
import Theorems.hex_56.hex_b0.Thm_Formalism_IndefR_Cx_OrthogonalPartDecomposition_part_orth
import Theorems.hex_cd.hex_d0.Thm_Formalism_L2_DIV_BlockDat_mem_ixFin
import Theorems.hex_dc.hex_92.Thm_Formalism_L2_DIV_IsAbsIrrChar_conj


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Module NumberField IsDedekindDomain Polynomial
open scoped Matrix ComplexOrder InnerProductSpace
noncomputable section
open Formalism Formalism.IndefR Formalism.IndefR.Cx
open Formalism.DivisionValues Formalism.L2 Formalism.L2.Indef Formalism.L2.DIV Formalism.L2.DIV.CyclotomicLifting Formalism.IndefR.Cx.EigenprojectionMatrices
variable {K : Type} [Field K] [NumberField K] [StarRing K]
variable {G : Type} [Group G] [Fintype G] {Pl0 T : Type} {m : ℕ}
variable (A : FamIn K G Pl0 T m) (X : CxData A.fam.amb)
variable (P0 : Subgroup G) (ψ0 : P0 →* Kˣ) (P1 : Subgroup G) (ψ1 : P1 →* Kˣ)
  (Dc : ∀ Zs : DefSub A.fam.amb, DefCols (A.side P1 ψ1 Zs)) (Sp : ∀ Zs : DefSub A.fam.amb, SPer (Dc Zs))
  (Zsc : DefSub A.fam.amb → IndefScale A.fam.base)
namespace Formalism.IndefR.Cx
theorem _root_.solution {s : ℕ} (hOk : A.fam.Ok s) (hH : HeckeRatR A) (hst : X.zs.Stable) (P : Subgroup G)
    (ψ : P →* Kˣ) (v : InfinitePlace K) (p q : A.fam.base.Ix) (hpq : p ≠ q)
    (x : Fin ((A.fam.side P ψ X.zs).dQ A.fam.μ0) → K) (hx : x ∈ (A.fam.side P ψ X.zs).Qp A.fam.μ0 p)
    (y : Fin ((A.fam.side P ψ X.zs).dQ A.fam.μ0) → K) (hy : y ∈ (A.fam.side P ψ X.zs).Qp A.fam.μ0 q) :
    Formalism.HermitianLatticesTheory.majAt (Pi.basisFun K _) ((A.fam.side P ψ X.zs).XQ A.fam.μ0) v x y = 0 := by
  have hok := hOk.what₂ A.fam.μ0
  have hZ : ∀ i, X.Z A.fam.μ0 ≤ (X.Z A.fam.μ0).comap ((A.fam.R A.fam.μ0).op i) := fun i =>
    Submodule.map_le_iff_le_comap.1 (hst.1 A.fam.μ0 (Sum.inl i))
  have hmemR : ∀ r : A.fam.base.Ix, r.1 ∈ (A.fam.R A.fam.μ0).resSet A.fam.X := fun r =>
    ((A.fam.R A.fam.μ0).mem_ixFin hok.comm _ _).1 r.2
  have hSS : ∀ z, (A.fam.R A.fam.μ0).HasRes q.1 z → ¬ (A.fam.R A.fam.μ0).HasRes p.1 z := by
    intro z hq hp
    exact hpq (Subtype.ext (OrthogonalPartDecomposition.res_eq (hmemR p) (hmemR q) hp hq))
  exact OrthogonalPartDecomposition.part_orth (B := A.fam.R A.fam.μ0) (ℓ := A.fam.lvl P ψ) (Z := X.Z A.fam.μ0)
    ⟨hOk.conj, hOk.irr, hok⟩ hH hZ v hSS hx hy
end Formalism.IndefR.Cx
