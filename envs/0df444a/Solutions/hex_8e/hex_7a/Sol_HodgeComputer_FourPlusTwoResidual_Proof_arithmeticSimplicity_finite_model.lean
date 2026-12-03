-- Prove2me | solution 1 for HodgeComputer.FourPlusTwoResidual.Proof.arithmeticSimplicity_finite_model
-- status  : ACCEPTED   (prove)
-- author  : @benediamond
-- created : 2026-12-02T19:05:30.472735+00:00
-- url     : https://prove2.me/submissions/e7ec3401-c6cb-4a26-bc78-2a826abdd5a2

import Definitions.hex_c2.hex_bf.Def_HodgeComputerFPT_ArithmeticSimplicity_Spread

set_option autoImplicit false

noncomputable section

namespace FptArithmeticSimplicity

open MvPolynomial Matrix FptMonomials FptStrictGrowth FptSymbols FptFermatPcurv FptJacobianFrame
open scoped BigOperators

section OpenDataLiftProof

variable {K : Type*} [Field K] [CharZero K]

theorem finite_connection_model {s κ m n : Type*} [Fintype s] [Fintype κ] [Fintype m] [Fintype n]
    (d : MvPolynomial (Fin 44) K) (P : Matrix Label s (Localization.Away d))
    (B : Fin 44 → Matrix Label Label (Localization.Away d))
    (C : Fin 44 → Matrix s s (Localization.Away d))
    (hP : ∀ e, P.map (parameterPartial d e) = P * C e - B e * P)
    (hB : ∀ e v, vectorRealize (openEquation d)
      (fun i => parameterPartial d e (v i) + (B e).mulVec v i) =
        connection (parameterPartial d e) (openEquation d) (vectorRealize (openEquation d) v))
    (M : κ → Matrix m n K) :
    ∃ S : Subalgebra ℤ K, Algebra.FiniteType ℤ S ∧
      ∃ (dS : MvPolynomial (Fin 44) S) (hdS : MvPolynomial.map S.val.toRingHom dS = d)
        (PS : Matrix Label s (Localization.Away dS))
        (BS : Fin 44 → Matrix Label Label (Localization.Away dS))
        (CS : Fin 44 → Matrix s s (Localization.Away dS)),
        PS.map (coefficientOpenMap S.val.toRingHom dS d hdS) = P ∧
        (∀ e, (BS e).map (coefficientOpenMap S.val.toRingHom dS d hdS) = B e) ∧
        (∀ e, (CS e).map (coefficientOpenMap S.val.toRingHom dS d hdS) = C e) ∧
        (∀ e, PS.map (parameterPartial dS e) = PS * CS e - BS e * PS) ∧
        ∃ wS : Fin 44 × Label → RelationWitness (Localization.Away dS),
          (∀ e j, relationMap (openEquation dS) (wS (e, j)) =
            connectionDefect (parameterPartial dS e) (openEquation dS) (BS e) j) ∧
          ∃ Q : κ → Matrix m n S,
            (∀ i, (Q i).map S.val.toRingHom = M i) ∧
            ∃ bad : Finset Nat.Primes, ∀ p : Nat.Primes, p ∉ bad →
              ∀ (L : Type*) [Field L] [IsAlgClosed L] [CharP L (p : ℕ)],
                ∃ ρ : S →+* L, ∀ i, ((Q i).map ρ).rank = (M i).rank := by
  classical
  choose certificate hcertificate using fun e => exists_frame_connection_certificates
    (parameterPartial d e) (openEquation d) (B e) (hB e)
  let witnesses : Fin 44 × Label → RelationWitness (Localization.Away d) :=
    fun q => certificate q.1 q.2
  let certificateValues := relationFamilyCoefficients witnesses
  let Index := (Label × s) ⊕ ((Fin 44 × Label × Label) ⊕
    ((Fin 44 × s × s) ⊕ certificateValues))
  let values : Index → Localization.Away d := fun q => match q with
    | .inl (i, j) => P i j
    | .inr (.inl (e, i, j)) => B e i j
    | .inr (.inr (.inl (e, i, j))) => C e i j
    | .inr (.inr (.inr c)) => c.val
  obtain ⟨S, hfinite, hconstants, Q, hQ, bad, hbad⟩ :=
    finite_matrices_spread M (openDataConstants d values)
  obtain ⟨dS, hdS, y, hy⟩ := openData_lift S d values hconstants
  let φ := coefficientOpenMap S.val.toRingHom dS d hdS
  let PS : Matrix Label s (Localization.Away dS) := fun i j => y (.inl (i, j))
  let BS : Fin 44 → Matrix Label Label (Localization.Away dS) :=
    fun e i j => y (.inr (.inl (e, i, j)))
  let CS : Fin 44 → Matrix s s (Localization.Away dS) :=
    fun e i j => y (.inr (.inr (.inl (e, i, j))))
  have hPS : PS.map φ = P := by ext i j; exact hy (.inl (i, j))
  have hBS (e : Fin 44) : (BS e).map φ = B e := by ext i j; exact hy (.inr (.inl (e, i, j)))
  have hCS (e : Fin 44) : (CS e).map φ = C e := by ext i j; exact hy (.inr (.inr (.inl (e, i, j))))
  have hmodeled (e : Fin 44) : PS.map (parameterPartial dS e) = PS * CS e - BS e * PS := by
    apply connection_identity_descends S.val.toRingHom Subtype.val_injective
      dS d hdS e PS (BS e) (CS e)
    change (PS.map φ).map (parameterPartial d e) =
      PS.map φ * (CS e).map φ - (BS e).map φ * PS.map φ
    rw [hPS, hBS, hCS]
    exact hP e
  have hc : ∀ c ∈ relationFamilyCoefficients witnesses, c ∈ Set.range φ := fun c hc =>
    ⟨y (.inr (.inr (.inr ⟨c, hc⟩))), hy (.inr (.inr (.inr ⟨c, hc⟩)))⟩
  obtain ⟨wS, hwS⟩ := relationFamily_lift φ witnesses hc
  have hcert (e : Fin 44) (j : Label) :
      relationMap (openEquation dS) (wS (e, j)) =
        connectionDefect (parameterPartial dS e) (openEquation dS) (BS e) j := by
    apply relationWitness_descends φ
      (coefficientOpenMap_injective S.val.toRingHom Subtype.val_injective dS d hdS)
      (openEquation dS) (openEquation d) (openEquation_map S.val.toRingHom dS d hdS)
      (wS (e, j)) (witnesses (e, j)) (hwS (e, j))
      (connectionDefect (parameterPartial dS e) (openEquation dS) (BS e) j)
      (connectionDefect (parameterPartial d e) (openEquation d) (B e) j) _ (hcertificate e j)
    rw [connectionDefect_map φ (parameterPartial dS e) (parameterPartial d e)
      (coefficientOpenMap_partial S.val.toRingHom dS d hdS e), openEquation_map, hBS]
  exact ⟨S, hfinite, dS, hdS, PS, BS, CS, hPS, hBS, hCS, hmodeled, wS, hcert, Q, hQ, bad, hbad⟩

end OpenDataLiftProof

end FptArithmeticSimplicity

end

open MvPolynomial Matrix FptMonomials FptStrictGrowth FptSymbols FptFermatPcurv FptJacobianFrame FptArithmeticSimplicity

universe u v u1 u2 u3 u4

theorem solution
    {K : Type u} [Field K] [CharZero K]
    {s : Type u1} {κ : Type u2} {m : Type u3} {n : Type u4}
    [Fintype s] [Fintype κ] [Fintype m] [Fintype n]
    (d : MvPolynomial (Fin 44) K) (P : Matrix Label s (Localization.Away d))
    (B : Fin 44 → Matrix Label Label (Localization.Away d))
    (C : Fin 44 → Matrix s s (Localization.Away d))
    (hP : ∀ e, P.map (parameterPartial d e) = P * C e - B e * P)
    (hB : ∀ e v, vectorRealize (openEquation d)
      (fun i => parameterPartial d e (v i) + (B e).mulVec v i) =
        connection (parameterPartial d e) (openEquation d) (vectorRealize (openEquation d) v))
    (M : κ → Matrix m n K) :
    ∃ S : Subalgebra ℤ K, Algebra.FiniteType ℤ S ∧
      ∃ (dS : MvPolynomial (Fin 44) S) (hdS : MvPolynomial.map S.val.toRingHom dS = d)
        (PS : Matrix Label s (Localization.Away dS))
        (BS : Fin 44 → Matrix Label Label (Localization.Away dS))
        (CS : Fin 44 → Matrix s s (Localization.Away dS)),
        PS.map (coefficientOpenMap S.val.toRingHom dS d hdS) = P ∧
        (∀ e, (BS e).map (coefficientOpenMap S.val.toRingHom dS d hdS) = B e) ∧
        (∀ e, (CS e).map (coefficientOpenMap S.val.toRingHom dS d hdS) = C e) ∧
        (∀ e, PS.map (parameterPartial dS e) = PS * CS e - BS e * PS) ∧
        ∃ wS : Fin 44 × Label → RelationWitness (Localization.Away dS),
          (∀ e j, relationMap (openEquation dS) (wS (e, j)) =
            connectionDefect (parameterPartial dS e) (openEquation dS) (BS e) j) ∧
          ∃ Q : κ → Matrix m n S,
            (∀ i, (Q i).map S.val.toRingHom = M i) ∧
            ∃ bad : Finset Nat.Primes, ∀ p : Nat.Primes, p ∉ bad →
              ∀ (L : Type v) [Field L] [IsAlgClosed L] [CharP L (p : ℕ)],
                ∃ ρ : S →+* L, ∀ i, ((Q i).map ρ).rank = (M i).rank :=
  FptArithmeticSimplicity.finite_connection_model d P B C hP hB M
