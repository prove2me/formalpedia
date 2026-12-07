-- Prove2me | solution 1 for GlobalTheory.T.split_local_schwartz_intertwine
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T20:59:08.824752+00:00
-- url     : https://prove2.me/submissions/b825f460-33df-49a8-aa63-6c2a79dd1163

import Mathlib
import Definitions.hex_f3.hex_80.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SplitLocalSchwartzIntertwine
import Mathlib
import Definitions.hex_c1.hex_e8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsLocPart
import Definitions.hex_cb.hex_8b.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_IsLocIsoRefl
import Definitions.hex_ad.hex_cb.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_InsP
import Definitions.hex_38.hex_54.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SplitLocalSchwartzIntertwineStatement
import Theorems.hex_f6.hex_83.Thm_GlobalTheory_AutMult_IsTensorMap_apply
import Theorems.hex_3d.hex_dc.Thm_GlobalTheory_CuspRep_CG_HasSat_card
import Theorems.hex_fe.hex_90.Thm_GlobalTheory_CuspRep_CuspSub_HasCentral_apply
import Theorems.hex_9d.hex_df.Thm_GlobalTheory_EvZeroStd_map_stdB
import Theorems.hex_d0.hex_89.Thm_GlobalTheory_LFun_HasParamOff_card
import Theorems.hex_13.hex_f4.Thm_GlobalTheory_LFun_HasSatGL_card
import Theorems.hex_eb.hex_10.Thm_GlobalTheory_LocalData_isLocalField


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped TensorProduct NNReal Matrix
open NumberField IsDedekindDomain MeasureTheory Filter Topology Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes ValuativeRel
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK GlobalTheory.StdPairCone GlobalTheory.EvZeroStd
open GlobalTheory.Doubling (absE)
attribute [local instance] GlobalTheory.LocalData.complRel GlobalTheory.LocalData.isLocalField
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ (k : Type) [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k] (ψ₀ : AddChar k ℂ),
    (∀ x : k, (∀ y ∈ 𝒪[k], ψ₀ (x * y) = 1) ↔ x ∈ 𝒪[k]) →
    ∀ (ν : kˣ →* ℂˣ) (ϖ : kˣ), GlobalTheory.SplitFlip.IsUnif ϖ → ∀ (c b a' : ℕ)
    (S : (Matrix (Fin a') (Fin (b + 2 + a')) k → ℂ) → Matrix (Fin a') (Fin (b + a')) k → ℂ),
    (∀ f ∈ SB (Matrix (Fin a') (Fin (b + 2 + a')) k), ∀ g ∈ SB (Matrix (Fin a') (Fin (b + 2 + a')) k), ∀ z : ℂ,
      S (z • f + g) = z • S f + S g) →
    (∀ f ∈ SB (Matrix (Fin a') (Fin (b + 2 + a')) k), ∀ r : Fin a' → k,
      S (fun Z => f (Z + Matrix.vecMulVec r (Pi.single ⟨b + 1, by omega⟩ 1))) = S f) →
    (∀ f ∈ SB (Matrix (Fin a') (Fin (b + 2 + a')) k), ∀ s : Fin a' → k,
      S (fun Z => ψ₀ (GlobalTheory.FlipMatch.pairM Z (Matrix.vecMulVec s (Pi.single 0 1))) * f Z) = S f) →
    (∀ f ∈ SB (Matrix (Fin a') (Fin (b + 2 + a')) k), ∀ Y : Matrix (Fin a') (Fin (b + a')) k,
      S (fun Z => f (Z + Y * (insP k b a')ᵀ)) = fun Z => S f (Z + Y)) →
    (∀ f ∈ SB (Matrix (Fin a') (Fin (b + 2 + a')) k), ∀ Y : Matrix (Fin a') (Fin (b + a')) k,
      S (fun Z => ψ₀ (GlobalTheory.FlipMatch.pairM Z (Y * (insP k b a')ᵀ)) * f Z) = fun Z => ψ₀ (GlobalTheory.FlipMatch.pairM Z Y) * S f Z) →
    S (Set.indicator {Z | ∀ i j, Z i j ∈ 𝒪[k]} 1) = Set.indicator {Z | ∀ i j, Z i j ∈ 𝒪[k]} 1 →
    stdB ν ϖ c (b + 2) a' ∈ SB (Matrix (Fin a') (Fin (b + 2 + a')) k) →
    S (stdB ν ϖ c (b + 2) a') = ((Nat.card 𝓀[k] : ℂ) ^ (-((c * a' : ℕ) : ℤ))) • stdB ν ϖ c b a' := by
  first | exact @GlobalTheory.EvZeroStd.map_stdB | exact GlobalTheory.EvZeroStd.map_stdB | (intros; apply GlobalTheory.EvZeroStd.map_stdB <;> assumption)
end _root_.GlobalTheory.T
