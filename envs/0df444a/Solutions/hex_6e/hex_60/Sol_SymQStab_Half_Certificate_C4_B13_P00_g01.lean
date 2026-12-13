-- Prove2me | solution 1 for SymQStab.Half.Certificate.C4_B13_P00_g01
-- status  : ACCEPTED   (prove)
-- author  : @bhiaibogf
-- created : 2026-12-12T23:48:47.331312+00:00
-- url     : https://prove2.me/submissions/d5358113-a874-418b-b9dd-fbab98716b1e

/-
Copyright 2026 Google LLC
Licensed under the Apache License, Version 2.0 (the "License"); you may not use this file except in compliance with the License. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0 Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and limitations under the License.
-/

/-
Modified from the Google Research Lean release v1.0.0 for Prove2Me.
Split the upstream replay at complete witness trees. Imports use registered Prove2Me modules.

Apache License
                           Version 2.0, January 2004
                        http://www.apache.org/licenses/

   TERMS AND CONDITIONS FOR USE, REPRODUCTION, AND DISTRIBUTION

   1. Definitions.

      "License" shall mean the terms and conditions for use, reproduction,
      and distribution as defined by Sections 1 through 9 of this document.

      "Licensor" shall mean the copyright owner or entity authorized by
      the copyright owner that is granting the License.

      "Legal Entity" shall mean the union of the acting entity and all
      other entities that control, are controlled by, or are under common
      control with that entity. For the purposes of this definition,
      "control" means (i) the power, direct or indirect, to cause the
      direction or management of such entity, whether by contract or
      otherwise, or (ii) ownership of fifty percent (50%) or more of the
      outstanding shares, or (iii) beneficial ownership of such entity.

      "You" (or "Your") shall mean an individual or Legal Entity
      exercising permissions granted by this License.

      "Source" form shall mean the preferred form for making modifications,
      including but not limited to software source code, documentation
      source, and configuration files.

      "Object" form shall mean any form resulting from mechanical
      transformation or translation of a Source form, including but
      not limited to compiled object code, generated documentation,
      and conversions to other media types.

      "Work" shall mean the work of authorship, whether in Source or
      Object form, made available under the License, as indicated by a
      copyright notice that is included in or attached to the work
      (an example is provided in the Appendix below).

      "Derivative Works" shall mean any work, whether in Source or Object
      form, that is based on (or derived from) the Work and for which the
      editorial revisions, annotations, elaborations, or other modifications
      represent, as a whole, an original work of authorship. For the purposes
      of this License, Derivative Works shall not include works that remain
      separable from, or merely link (or bind by name) to the interfaces of,
      the Work and Derivative Works thereof.

      "Contribution" shall mean any work of authorship, including
      the original version of the Work and any modifications or additions
      to that Work or Derivative Works thereof, that is intentionally
      submitted to Licensor for inclusion in the Work by the copyright owner
      or by an individual or Legal Entity authorized to submit on behalf of
      the copyright owner. For the purposes of this definition, "submitted"
      means any form of electronic, verbal, or written communication sent
      to the Licensor or its representatives, including but not limited to
      communication on electronic mailing lists, source code control systems,
      and issue tracking systems that are managed by, or on behalf of, the
      Licensor for the purpose of discussing and improving the Work, but
      excluding communication that is conspicuously marked or otherwise
      designated in writing by the copyright owner as "Not a Contribution."

      "Contributor" shall mean Licensor and any individual or Legal Entity
      on behalf of whom a Contribution has been received by Licensor and
      subsequently incorporated within the Work.

   2. Grant of Copyright License. Subject to the terms and conditions of
      this License, each Contributor hereby grants to You a perpetual,
      worldwide, non-exclusive, no-charge, royalty-free, irrevocable
      copyright license to reproduce, prepare Derivative Works of,
      publicly display, publicly perform, sublicense, and distribute the
      Work and such Derivative Works in Source or Object form.

   3. Grant of Patent License. Subject to the terms and conditions of
      this License, each Contributor hereby grants to You a perpetual,
      worldwide, non-exclusive, no-charge, royalty-free, irrevocable
      (except as stated in this section) patent license to make, have made,
      use, offer to sell, sell, import, and otherwise transfer the Work,
      where such license applies only to those patent claims licensable
      by such Contributor that are necessarily infringed by their
      Contribution(s) alone or by combination of their Contribution(s)
      with the Work to which such Contribution(s) was submitted. If You
      institute patent litigation against any entity (including a
      cross-claim or counterclaim in a lawsuit) alleging that the Work
      or a Contribution incorporated within the Work constitutes direct
      or contributory patent infringement, then any patent licenses
      granted to You under this License for that Work shall terminate
      as of the date such litigation is filed.

   4. Redistribution. You may reproduce and distribute copies of the
      Work or Derivative Works thereof in any medium, with or without
      modifications, and in Source or Object form, provided that You
      meet the following conditions:

      (a) You must give any other recipients of the Work or
          Derivative Works a copy of this License; and

      (b) You must cause any modified files to carry prominent notices
          stating that You changed the files; and

      (c) You must retain, in the Source form of any Derivative Works
          that You distribute, all copyright, patent, trademark, and
          attribution notices from the Source form of the Work,
          excluding those notices that do not pertain to any part of
          the Derivative Works; and

      (d) If the Work includes a "NOTICE" text file as part of its
          distribution, then any Derivative Works that You distribute must
          include a readable copy of the attribution notices contained
          within such NOTICE file, excluding those notices that do not
          pertain to any part of the Derivative Works, in at least one
          of the following places: within a NOTICE text file distributed
          as part of the Derivative Works; within the Source form or
          documentation, if provided along with the Derivative Works; or,
          within a display generated by the Derivative Works, if and
          wherever such third-party notices normally appear. The contents
          of the NOTICE file are for informational purposes only and
          do not modify the License. You may add Your own attribution
          notices within Derivative Works that You distribute, alongside
          or as an addendum to the NOTICE text from the Work, provided
          that such additional attribution notices cannot be construed
          as modifying the License.

      You may add Your own copyright statement to Your modifications and
      may provide additional or different license terms and conditions
      for use, reproduction, or distribution of Your modifications, or
      for any such Derivative Works as a whole, provided Your use,
      reproduction, and distribution of the Work otherwise complies with
      the conditions stated in this License.

   5. Submission of Contributions. Unless You explicitly state otherwise,
      any Contribution intentionally submitted for inclusion in the Work
      by You to the Licensor shall be under the terms and conditions of
      this License, without any additional terms or conditions.
      Notwithstanding the above, nothing herein shall supersede or modify
      the terms of any separate license agreement you may have executed
      with Licensor regarding such Contributions.

   6. Trademarks. This License does not grant permission to use the trade
      names, trademarks, service marks, or product names of the Licensor,
      except as required for reasonable and customary use in describing the
      origin of the Work and reproducing the content of the NOTICE file.

   7. Disclaimer of Warranty. Unless required by applicable law or
      agreed to in writing, Licensor provides the Work (and each
      Contributor provides its Contributions) on an "AS IS" BASIS,
      WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or
      implied, including, without limitation, any warranties or conditions
      of TITLE, NON-INFRINGEMENT, MERCHANTABILITY, or FITNESS FOR A
      PARTICULAR PURPOSE. You are solely responsible for determining the
      appropriateness of using or redistributing the Work and assume any
      risks associated with Your exercise of permissions under this License.

   8. Limitation of Liability. In no event and under no legal theory,
      whether in tort (including negligence), contract, or otherwise,
      unless required by applicable law (such as deliberate and grossly
      negligent acts) or agreed to in writing, shall any Contributor be
      liable to You for damages, including any direct, indirect, special,
      incidental, or consequential damages of any character arising as a
      result of this License or out of the use or inability to use the
      Work (including but not limited to damages for loss of goodwill,
      work stoppage, computer failure or malfunction, or any and all
      other commercial damages or losses), even if such Contributor
      has been advised of the possibility of such damages.

   9. Accepting Warranty or Additional Liability. While redistributing
      the Work or Derivative Works thereof, You may choose to offer,
      and charge a fee for, acceptance of support, warranty, indemnity,
      or other liability obligations and/or rights consistent with this
      License. However, in accepting such obligations, You may act only
      on Your own behalf and on Your sole responsibility, not on behalf
      of any other Contributor, and only if You agree to indemnify,
      defend, and hold each Contributor harmless for any liability
      incurred by, or claims asserted against, such Contributor by reason
      of your accepting any such warranty or additional liability.

   END OF TERMS AND CONDITIONS

   APPENDIX: How to apply the Apache License to your work.

      To apply the Apache License to your work, attach the following
      boilerplate notice, with the fields enclosed by brackets "[]"
      replaced with your own identifying information. (Don't include
      the brackets!)  The text should be enclosed in the appropriate
      comment syntax for the file format. We also recommend that a
      file or class name and description of purpose be included on the
      same "printed page" as the copyright notice for easier
      identification within third-party archives.

   Copyright [yyyy] [name of copyright owner]

   Licensed under the Apache License, Version 2.0 (the "License");
   you may not use this file except in compliance with the License.
   You may obtain a copy of the License at

       http://www.apache.org/licenses/LICENSE-2.0

   Unless required by applicable law or agreed to in writing, software
   distributed under the License is distributed on an "AS IS" BASIS,
   WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied.
   See the License for the specific language governing permissions and
   limitations under the License.
-/
import Definitions.hex_fe.hex_77.Def_YuHalf_Cert_Data_C4_B13_Base
import Definitions.hex_c3.hex_6d.Def_YuHalf_Cert_Check4Fast

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxHeartbeats 0
set_option maxRecDepth 150000
set_option Elab.async false

open YuHalf.Cert
open YuHalf.Cert.KernelEval
open YuHalf.Cert.ProfileEval
open YuHalf.Cert.Check4Eval
open YuHalf.Cert.Check4Fast
open YuHalf.Cert.Data

namespace YuHalf.Cert.Data

open YuHalf.Cert
open YuHalf.Cert.KernelEval
open YuHalf.Cert.ProfileEval
open YuHalf.Cert.Check4Eval
open YuHalf.Cert.Check4Fast

private theorem c4_B13_sub_5_p0 :
    evalC4Tree fn4_B13_s0_1 ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423208130643617087462067121684480, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩
      (.spC (.spC (.spC (.lf 23402919 63962241) (.lf 23402919 63962241)) (.spC (.lf 22727834 61306910) (.lf 22727834 61306910))) (.spC (.spC (.lf 22207446 59177272) (.lf 22207446 59177272)) (.spC (.lf 21863145 57541840) (.lf 21863145 57541840)))) = true :=
  (evalC4Tree_of_params p_fn4_B13_s0_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B13_sub_5_p1 :
    evalC4Tree fn4_B13_s0_1 ⟨6277101735386680763835789423208130643617087462067121684480, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩
      (.spC (.spC (.spC (.lf 21533373 56102163) (.lf 21533373 56102163)) (.spC (.lf 21282498 54931417) (.lf 21282498 54931417))) (.spC (.spC (.lf 21118155 53984988) (.lf 21118155 53984988)) (.spC (.lf 20953811 53122184) (.lf 20953811 53122184)))) = true :=
  (evalC4Tree_of_params p_fn4_B13_s0_1 _ _ _ _ _).trans (by decide +kernel)

theorem c4_B13_sub_5 :
    evalC4Tree fn4_B13_s0_1 ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩
      (.spC (.spC (.spC (.spC (.lf 23402919 63962241) (.lf 23402919 63962241)) (.spC (.lf 22727834 61306910) (.lf 22727834 61306910))) (.spC (.spC (.lf 22207446 59177272) (.lf 22207446 59177272)) (.spC (.lf 21863145 57541840) (.lf 21863145 57541840)))) (.spC (.spC (.spC (.lf 21533373 56102163) (.lf 21533373 56102163)) (.spC (.lf 21282498 54931417) (.lf 21282498 54931417))) (.spC (.spC (.lf 21118155 53984988) (.lf 21118155 53984988)) (.spC (.lf 20953811 53122184) (.lf 20953811 53122184))))) = true :=
  (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423208130643617087462067121684480, 0, true⟩) (by decide +kernel) c4_B13_sub_5_p0 c4_B13_sub_5_p1)

private theorem c4_B13_sub_6_p0 :
    evalC4Tree fn4_B13_s0_1 ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423208130643617087462067121684480, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩
      (.spC (.spC (.spC (.lf 38548556 105699973) (.lf 38548556 105699973)) (.spC (.lf 38025611 102823772) (.lf 38025611 102823772))) (.spC (.spC (.lf 37657847 100543349) (.lf 37657847 100543349)) (.lf 37511318 99664178))) = true :=
  (evalC4Tree_of_params p_fn4_B13_s0_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B13_sub_6_p1 :
    evalC4Tree fn4_B13_s0_1 ⟨6277101735386680763835789423208130643617087462067121684480, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩
      (.spC (.spC (.lf 37186858 96698010) (.lf 37186858 96698010)) (.spC (.lf 37078231 94706504) (.lf 37078231 94706504))) = true :=
  (evalC4Tree_of_params p_fn4_B13_s0_1 _ _ _ _ _).trans (by decide +kernel)

theorem c4_B13_sub_6 :
    evalC4Tree fn4_B13_s0_1 ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩
      (.spC (.spC (.spC (.spC (.lf 38548556 105699973) (.lf 38548556 105699973)) (.spC (.lf 38025611 102823772) (.lf 38025611 102823772))) (.spC (.spC (.lf 37657847 100543349) (.lf 37657847 100543349)) (.lf 37511318 99664178))) (.spC (.spC (.lf 37186858 96698010) (.lf 37186858 96698010)) (.spC (.lf 37078231 94706504) (.lf 37078231 94706504)))) = true :=
  (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423208130643617087462067121684480, 0, true⟩) (by decide +kernel) c4_B13_sub_6_p0 c4_B13_sub_6_p1)

theorem c4_B13_sub_7 :
    evalC4Tree fn4_B13_s0_1 ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩ ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩
      (.spC (.spC (.spC (.lf 68668557 187974863) (.lf 68668557 187974863)) (.spC (.lf 68334566 182764603) (.lf 68334566 182764603))) (.spC (.spC (.lf 68601433 179557636) (.lf 68601433 179557636)) (.spC (.lf 69138430 177543895) (.lf 69138430 177543895)))) = true :=
  (evalC4Tree_of_params p_fn4_B13_s0_1 _ _ _ _ _).trans (by decide +kernel)

theorem c4_B13_sub_8 :
    evalC4Tree fn4_B13_s0_1 ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩ ⟨6277101735386680763835789423217569936416638486663227506688, 0, true⟩
      (.spC (.spC (.spC (.lf 128821021 357494292) (.lf 128821021 357494292)) (.lf 129831382 351053241)) (.spC (.lf 131871993 345939780) (.lf 131871993 345939780))) = true :=
  (evalC4Tree_of_params p_fn4_B13_s0_1 _ _ _ _ _).trans (by decide +kernel)

theorem c4_B13_sub_9 :
    evalC4Tree fn4_B13_s0_1 ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423217569936416638486663227506688, 0, true⟩ ⟨6277101735386680763835789423227473456730921528862420500480, 0, true⟩
      (.spC (.spC (.lf 249643815 698853288) (.lf 249643815 698853288)) (.spC (.lf 256057589 687999209) (.lf 256057589 687999209))) = true :=
  (evalC4Tree_of_params p_fn4_B13_s0_1 _ _ _ _ _).trans (by decide +kernel)

theorem c4_B13_sub_10 :
    evalC4Tree fn4_B13_s0_1 ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423227473456730921528862420500480, 0, true⟩ ⟨6277101735386680763835789423247280497359487613260806488064, 0, true⟩
      (.spC (.lf 489498144 1398032831) (.lf 489498144 1398032831)) = true :=
  (evalC4Tree_of_params p_fn4_B13_s0_1 _ _ _ _ _).trans (by decide +kernel)

theorem c4_B13_sub_11 :
    evalC4Tree fn4_B13_s0_1 ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423247280497359487613260806488064, 0, true⟩ ⟨6277101735386680763835789423286894578616619782057578463232, 0, true⟩
      (.spT (.lf 784348148 2329242055) (.lf 929597805 2779515992)) = true :=
  (evalC4Tree_of_params p_fn4_B13_s0_1 _ _ _ _ _).trans (by decide +kernel)

theorem c4_B13_bot_s0_2 :
    (let xBot := (B.mul (SValPt (B.ofRat 1 128)).lowerBall xSmallRatio).lowerBall
     band (B.pos xBot) (B.lt xBot (B.add (B.mul (B.two) (B.ofRat 1 128)) (B.zero)))) = true := by
  simp (config := { zeta := false }) only [fastSValPt_eq]; decide +kernel

private theorem c4_B13_sub_13_p0 :
    evalC4Tree fn4_B13_s0_2 ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208324071748225802735074672640, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spC (.spT (.lf 11730735 29596604) (.lf 14437827 36364336)) (.spT (.lf 11639445 29186239) (.lf 14325471 36013221))) (.spC (.spT (.lf 11560230 28787252) (.lf 14227975 35678927)) (.spT (.lf 11470267 28522554) (.lf 14117252 35360597)))) = true :=
  (evalC4Tree_of_params p_fn4_B13_s0_2 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B13_sub_13_p1 :
    evalC4Tree fn4_B13_s0_2 ⟨6277101735386680763835789423208324071748225802735074672640, 0, true⟩ ⟨6277101735386680763835789423208362757374453470868665270272, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spC (.spT (.lf 11392178 28253002) (.lf 14021142 35044493)) (.spT (.lf 11216786 27883677) (.lf 13939307 34744429))) (.spC (.spT (.lf 11129495 27638753) (.lf 13830828 34446114)) (.spT (.lf 10956988 27288054) (.lf 13749946 34163027)))) = true :=
  (evalC4Tree_of_params p_fn4_B13_s0_2 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B13_sub_13_p2 :
    evalC4Tree fn4_B13_s0_2 ⟨6277101735386680763835789423208362757374453470868665270272, 0, true⟩ ⟨6277101735386680763835789423208401443000681139002255867904, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spC (.spT (.lf 10894140 27050595) (.lf 13671078 33886134)) (.spT (.lf 10830432 26824076) (.lf 13591130 33619641))) (.spC (.spT (.lf 10746922 26482704) (.lf 13486333 33331232)) (.spT (.lf 10684074 26181405) (.lf 13407466 33094630)))) = true :=
  (evalC4Tree_of_params p_fn4_B13_s0_2 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B13_sub_13_p3 :
    evalC4Tree fn4_B13_s0_2 ⟨6277101735386680763835789423208401443000681139002255867904, 0, true⟩ ⟨6277101735386680763835789423208440128626908807135846465536, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spC (.spT (.lf 10631495 25966484) (.lf 13341483 32845686)) (.spT (.lf 10559031 25766548) (.lf 13250548 32598862))) (.spC (.spT (.lf 10517864 25560714) (.lf 13198888 32366391)) (.spT (.lf 10251447 25369327) (.lf 13121852 32135282)))) = true :=
  (evalC4Tree_of_params p_fn4_B13_s0_2 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B13_sub_13_p4 :
    evalC4Tree fn4_B13_s0_2 ⟨6277101735386680763835789423208440128626908807135846465536, 0, true⟩ ⟨6277101735386680763835789423208478814253136475269437063168, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spC (.spT (.lf 10196844 25080922) (.lf 13051960 31912808)) (.spT (.lf 10157090 24891297) (.lf 13001076 31696547))) (.spC (.spT (.lf 10097778 24627890) (.lf 12925156 31494379)) (.spT (.lf 10048616 24447369) (.lf 12862229 31280428)))) = true :=
  (evalC4Tree_of_params p_fn4_B13_s0_2 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B13_sub_13_p5 :
    evalC4Tree fn4_B13_s0_2 ⟨6277101735386680763835789423208478814253136475269437063168, 0, true⟩ ⟨6277101735386680763835789423208517499879364143403027660800, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spC (.spT (.lf 10000137 24281916) (.lf 12800175 31082009)) (.spT (.lf 9951451 24016089) (.lf 12737857 30882590))) (.spC (.spT (.lf 9902859 23863196) (.lf 12675660 30696169)) (.spT (.lf 9864289 23606030) (.lf 12626290 30511033)))) = true :=
  (evalC4Tree_of_params p_fn4_B13_s0_2 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B13_sub_13_p6 :
    evalC4Tree fn4_B13_s0_2 ⟨6277101735386680763835789423208517499879364143403027660800, 0, true⟩ ⟨6277101735386680763835789423208556185505591811536618258432, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spC (.spT (.lf 9815882 23454650) (.lf 12564329 30325768)) (.spT (.lf 9768093 23316827) (.lf 12503159 30154492))) (.spC (.spT (.lf 9730010 23160641) (.lf 12454413 29971648)) (.spT (.lf 9498235 23017251) (.lf 12405858 29801705)))) = true :=
  (evalC4Tree_of_params p_fn4_B13_s0_2 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B13_sub_13_p7 :
    evalC4Tree fn4_B13_s0_2 ⟨6277101735386680763835789423208556185505591811536618258432, 0, true⟩ ⟨6277101735386680763835789423208594871131819479670208856064, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spC (.spT (.lf 9461202 22693464) (.lf 12357489 29644552)) (.spT (.lf 9424317 22551943) (.lf 12309312 29475931))) (.spC (.spT (.lf 9387574 22423017) (.lf 12261322 29320011)) (.spT (.lf 9350976 22294548) (.lf 12213519 29164653)))) = true :=
  (evalC4Tree_of_params p_fn4_B13_s0_2 _ _ _ _ _).trans (by decide +kernel)

theorem c4_B13_sub_13 :
    evalC4Tree fn4_B13_s0_2 ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208594871131819479670208856064, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spC (.spC (.spC (.spC (.spT (.lf 11730735 29596604) (.lf 14437827 36364336)) (.spT (.lf 11639445 29186239) (.lf 14325471 36013221))) (.spC (.spT (.lf 11560230 28787252) (.lf 14227975 35678927)) (.spT (.lf 11470267 28522554) (.lf 14117252 35360597)))) (.spC (.spC (.spT (.lf 11392178 28253002) (.lf 14021142 35044493)) (.spT (.lf 11216786 27883677) (.lf 13939307 34744429))) (.spC (.spT (.lf 11129495 27638753) (.lf 13830828 34446114)) (.spT (.lf 10956988 27288054) (.lf 13749946 34163027))))) (.spC (.spC (.spC (.spT (.lf 10894140 27050595) (.lf 13671078 33886134)) (.spT (.lf 10830432 26824076) (.lf 13591130 33619641))) (.spC (.spT (.lf 10746922 26482704) (.lf 13486333 33331232)) (.spT (.lf 10684074 26181405) (.lf 13407466 33094630)))) (.spC (.spC (.spT (.lf 10631495 25966484) (.lf 13341483 32845686)) (.spT (.lf 10559031 25766548) (.lf 13250548 32598862))) (.spC (.spT (.lf 10517864 25560714) (.lf 13198888 32366391)) (.spT (.lf 10251447 25369327) (.lf 13121852 32135282)))))) (.spC (.spC (.spC (.spC (.spT (.lf 10196844 25080922) (.lf 13051960 31912808)) (.spT (.lf 10157090 24891297) (.lf 13001076 31696547))) (.spC (.spT (.lf 10097778 24627890) (.lf 12925156 31494379)) (.spT (.lf 10048616 24447369) (.lf 12862229 31280428)))) (.spC (.spC (.spT (.lf 10000137 24281916) (.lf 12800175 31082009)) (.spT (.lf 9951451 24016089) (.lf 12737857 30882590))) (.spC (.spT (.lf 9902859 23863196) (.lf 12675660 30696169)) (.spT (.lf 9864289 23606030) (.lf 12626290 30511033))))) (.spC (.spC (.spC (.spT (.lf 9815882 23454650) (.lf 12564329 30325768)) (.spT (.lf 9768093 23316827) (.lf 12503159 30154492))) (.spC (.spT (.lf 9730010 23160641) (.lf 12454413 29971648)) (.spT (.lf 9498235 23017251) (.lf 12405858 29801705)))) (.spC (.spC (.spT (.lf 9461202 22693464) (.lf 12357489 29644552)) (.spT (.lf 9424317 22551943) (.lf 12309312 29475931))) (.spC (.spT (.lf 9387574 22423017) (.lf 12261322 29320011)) (.spT (.lf 9350976 22294548) (.lf 12213519 29164653))))))) = true :=
  (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423208440128626908807135846465536, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423208362757374453470868665270272, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423208324071748225802735074672640, 0, true⟩) (by decide +kernel) c4_B13_sub_13_p0 c4_B13_sub_13_p1) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423208401443000681139002255867904, 0, true⟩) (by decide +kernel) c4_B13_sub_13_p2 c4_B13_sub_13_p3)) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423208517499879364143403027660800, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423208478814253136475269437063168, 0, true⟩) (by decide +kernel) c4_B13_sub_13_p4 c4_B13_sub_13_p5) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423208556185505591811536618258432, 0, true⟩) (by decide +kernel) c4_B13_sub_13_p6 c4_B13_sub_13_p7)))

end YuHalf.Cert.Data

theorem solution :
    (evalC4Tree fn4_B13_s0_1 ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩
      (.spC (.spC (.spC (.spC (.lf 23402919 63962241) (.lf 23402919 63962241)) (.spC (.lf 22727834 61306910) (.lf 22727834 61306910))) (.spC (.spC (.lf 22207446 59177272) (.lf 22207446 59177272)) (.spC (.lf 21863145 57541840) (.lf 21863145 57541840)))) (.spC (.spC (.spC (.lf 21533373 56102163) (.lf 21533373 56102163)) (.spC (.lf 21282498 54931417) (.lf 21282498 54931417))) (.spC (.spC (.lf 21118155 53984988) (.lf 21118155 53984988)) (.spC (.lf 20953811 53122184) (.lf 20953811 53122184))))) = true) ∧
    (evalC4Tree fn4_B13_s0_1 ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩
      (.spC (.spC (.spC (.spC (.lf 38548556 105699973) (.lf 38548556 105699973)) (.spC (.lf 38025611 102823772) (.lf 38025611 102823772))) (.spC (.spC (.lf 37657847 100543349) (.lf 37657847 100543349)) (.lf 37511318 99664178))) (.spC (.spC (.lf 37186858 96698010) (.lf 37186858 96698010)) (.spC (.lf 37078231 94706504) (.lf 37078231 94706504)))) = true) ∧
    (evalC4Tree fn4_B13_s0_1 ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩ ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩
      (.spC (.spC (.spC (.lf 68668557 187974863) (.lf 68668557 187974863)) (.spC (.lf 68334566 182764603) (.lf 68334566 182764603))) (.spC (.spC (.lf 68601433 179557636) (.lf 68601433 179557636)) (.spC (.lf 69138430 177543895) (.lf 69138430 177543895)))) = true) ∧
    (evalC4Tree fn4_B13_s0_1 ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩ ⟨6277101735386680763835789423217569936416638486663227506688, 0, true⟩
      (.spC (.spC (.spC (.lf 128821021 357494292) (.lf 128821021 357494292)) (.lf 129831382 351053241)) (.spC (.lf 131871993 345939780) (.lf 131871993 345939780))) = true) ∧
    (evalC4Tree fn4_B13_s0_1 ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423217569936416638486663227506688, 0, true⟩ ⟨6277101735386680763835789423227473456730921528862420500480, 0, true⟩
      (.spC (.spC (.lf 249643815 698853288) (.lf 249643815 698853288)) (.spC (.lf 256057589 687999209) (.lf 256057589 687999209))) = true) ∧
    (evalC4Tree fn4_B13_s0_1 ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423227473456730921528862420500480, 0, true⟩ ⟨6277101735386680763835789423247280497359487613260806488064, 0, true⟩
      (.spC (.lf 489498144 1398032831) (.lf 489498144 1398032831)) = true) ∧
    (evalC4Tree fn4_B13_s0_1 ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423247280497359487613260806488064, 0, true⟩ ⟨6277101735386680763835789423286894578616619782057578463232, 0, true⟩
      (.spT (.lf 784348148 2329242055) (.lf 929597805 2779515992)) = true) ∧
    ((let xBot := (B.mul (SValPt (B.ofRat 1 128)).lowerBall xSmallRatio).lowerBall
     band (B.pos xBot) (B.lt xBot (B.add (B.mul (B.two) (B.ofRat 1 128)) (B.zero)))) = true) ∧
    (evalC4Tree fn4_B13_s0_2 ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208594871131819479670208856064, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spC (.spC (.spC (.spC (.spT (.lf 11730735 29596604) (.lf 14437827 36364336)) (.spT (.lf 11639445 29186239) (.lf 14325471 36013221))) (.spC (.spT (.lf 11560230 28787252) (.lf 14227975 35678927)) (.spT (.lf 11470267 28522554) (.lf 14117252 35360597)))) (.spC (.spC (.spT (.lf 11392178 28253002) (.lf 14021142 35044493)) (.spT (.lf 11216786 27883677) (.lf 13939307 34744429))) (.spC (.spT (.lf 11129495 27638753) (.lf 13830828 34446114)) (.spT (.lf 10956988 27288054) (.lf 13749946 34163027))))) (.spC (.spC (.spC (.spT (.lf 10894140 27050595) (.lf 13671078 33886134)) (.spT (.lf 10830432 26824076) (.lf 13591130 33619641))) (.spC (.spT (.lf 10746922 26482704) (.lf 13486333 33331232)) (.spT (.lf 10684074 26181405) (.lf 13407466 33094630)))) (.spC (.spC (.spT (.lf 10631495 25966484) (.lf 13341483 32845686)) (.spT (.lf 10559031 25766548) (.lf 13250548 32598862))) (.spC (.spT (.lf 10517864 25560714) (.lf 13198888 32366391)) (.spT (.lf 10251447 25369327) (.lf 13121852 32135282)))))) (.spC (.spC (.spC (.spC (.spT (.lf 10196844 25080922) (.lf 13051960 31912808)) (.spT (.lf 10157090 24891297) (.lf 13001076 31696547))) (.spC (.spT (.lf 10097778 24627890) (.lf 12925156 31494379)) (.spT (.lf 10048616 24447369) (.lf 12862229 31280428)))) (.spC (.spC (.spT (.lf 10000137 24281916) (.lf 12800175 31082009)) (.spT (.lf 9951451 24016089) (.lf 12737857 30882590))) (.spC (.spT (.lf 9902859 23863196) (.lf 12675660 30696169)) (.spT (.lf 9864289 23606030) (.lf 12626290 30511033))))) (.spC (.spC (.spC (.spT (.lf 9815882 23454650) (.lf 12564329 30325768)) (.spT (.lf 9768093 23316827) (.lf 12503159 30154492))) (.spC (.spT (.lf 9730010 23160641) (.lf 12454413 29971648)) (.spT (.lf 9498235 23017251) (.lf 12405858 29801705)))) (.spC (.spC (.spT (.lf 9461202 22693464) (.lf 12357489 29644552)) (.spT (.lf 9424317 22551943) (.lf 12309312 29475931))) (.spC (.spT (.lf 9387574 22423017) (.lf 12261322 29320011)) (.spT (.lf 9350976 22294548) (.lf 12213519 29164653))))))) = true) :=
  ⟨c4_B13_sub_5, c4_B13_sub_6, c4_B13_sub_7, c4_B13_sub_8, c4_B13_sub_9, c4_B13_sub_10, c4_B13_sub_11, c4_B13_bot_s0_2, c4_B13_sub_13⟩
